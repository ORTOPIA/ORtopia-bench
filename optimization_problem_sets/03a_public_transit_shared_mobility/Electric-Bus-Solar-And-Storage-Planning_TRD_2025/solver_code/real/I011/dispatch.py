"""Joint solar, charging and storage optimization for an I011 duty plan.

Usage: python dispatch.py instance.json output.json [seed.json]
With a seed, retain the initial bus duties and resolve their station windows.
Otherwise construct a five-duty cover and assign the available charging slots.
"""

import copy
import hashlib
import itertools
import json
import math
import sys
from pathlib import Path

import numpy as np
from scipy.optimize import linprog, linear_sum_assignment
from scipy.sparse import coo_matrix

raw = Path(sys.argv[1]).read_bytes()
sha = hashlib.sha256(raw).hexdigest()
if sha != "5f2327b2a72f5023dca8737cc294ca4e5765ad029ea25a0eb58c090c82ac3688":
    raise ValueError("Expected P0173 real/I011")
c = json.loads(raw)
t = c["trips"]
p = dict(
    problem_id=c["problem_id"],
    instance_id=c["instance_id"],
    schema_version="benchmark.template.v1",
    instance_sha256=sha,
    decisions=dict(PV_BES_kW_kWh=[[0, 0] for _ in range(3)]),
)


def initial():
    n = len(t)
    cost = np.full((n, n), 10000000, dtype=float)
    for i, x in enumerate(t):
        for j, y in enumerate(t):
            if x["dest"] == y["origin"] and x["e"] <= y["b"]:
                cost[i, j] = np.sqrt(y["b"] - x["e"])
    left, right = linear_sum_assignment(cost)
    succ = {int(i): int(j) for i, j in zip(left, right) if cost[i, j] < 10000000}
    routes = []
    for i in sorted(set(range(n)) - set(succ.values())):
        route = []
        while True:
            route.append(dict(trip=i, minute_Wh=[]))
            if i not in succ:
                break
            i = succ[i]
        routes.append(route)
    return routes


def model(routes):
    # Reassign each currently unused minute to a bus still at its terminal.
    windows = [[[] for m in range(1440)] for b in range(3)]
    own = [[-1] * 1440 for _ in range(3)]
    for path in routes:
        for j, r0 in enumerate(path):
            i = r0["trip"]
            o = t[path[j + 1]["trip"]]["origin"] if j + 1 < len(path) else 0
            b = t[i]["dest"] if o else 0
            for m in range(
                t[i]["e"] + c["road_minutes"][t[i]["dest"]][o],
                t[path[j + 1]["trip"]]["b"] if o else 1440,
            ):
                windows[b][m].append(i)
            for m, amount in r0["minute_Wh"]:
                assert i in windows[b][m]
                own[b][m] = i
    for b in range(3):
        last = -1
        for m in range(1440):
            l = windows[b][m]
            if l and own[b][m] < 0:
                own[b][m] = last if last in l else l[0]
            last = own[b][m]
    return windows, own


def lp(pathlist, own, rate):
    # A slot ends when the irradiance or the identity of the charging bus changes.
    cost = []
    bounds = []
    ub = []
    y = []
    eq = []
    z = []

    def var(c=0, l=0, h=None):
        cost.append(c)
        bounds.append((l, h))
        return len(cost) - 1

    def le(q, b=0):
        ub.append(q)
        y.append(b)

    def equal(q, b=0):
        eq.append(q)
        z.append(b)

    def matrix(rows):
        i, j, k = zip(
            *[(i, v, h) for i, row in enumerate(rows) for v, h in row.items()]
        )
        return coo_matrix((k, (i, j)), shape=(len(rows), len(cost))).tocsr()

    slots = []
    by = [{} for _ in range(73)]
    ins = []
    for b in range(3):
        pv = var(1250 / 5475, 0, 1000)
        bat = var(250 / 5475, 0, 1000)
        ins.append((pv, bat))
        state = [None] * 3
        for (_, col), seq in itertools.groupby(
            range(1440), key=lambda m: (m // 10, (own[b][m],) if own[b][m] >= 0 else ())
        ):
            tt = list(seq)
            first = tt[0]
            length = len(tt)
            rad = [c["solar_J_cm2_tenths"][w][first // 10] * 17 / 12 for w in range(3)]
            if not col and max(rad) == 0:
                continue
            q = {i: var(0, 0, min(4500, rate * 1000 // 60) * length) for i in col}
            if len(q) > 1:
                le({v: 1 for v in q.values()}, min(4500, rate * 1000 // 60) * length)
            if q:
                for i, v in q.items():
                    by[i][v] = 1
            sc = []
            slots.append((b, tt, q, sc))
            for w in range(3):
                if rad[w] == 0 and not q:
                    sc.append(None)
                    continue
                g = var(c["tariff_microEUR_kWh"][first // 60] * length / 180000000000)
                d = var(0, 0, None if q else 0)
                ch = var(0, 0, None if rad[w] else 0)
                so = var(0, None, None)
                direct = var(0, 0, None if q and rad[w] else 0)
                le({direct: 1, ch: 1, pv: -rad[w]})
                le({d: 1, bat: -500})
                le({ch: 1, bat: -500})
                equal(
                    {**{v: 60 / length for v in q.values()}, direct: -1, d: -1, g: -1}
                )
                le({so: 1, bat: -400})
                le({so: -1, bat: -400})
                row = {so: 1, ch: -length * 19 / 1200, d: length / 57}
                if state[w] != None:
                    row[state[w]] = -1
                equal(row)
                state[w] = so
                sc.append((ch, d, direct, g))
        for prev in state:
            le({prev: -1})
    for path in pathlist:
        h = None
        for j, r0 in enumerate(path):
            i = r0["trip"]
            u = t[i]
            used = (
                c["road_Wh"][t[path[j - 1]["trip"]]["dest"] if j else 0][u["origin"]]
                + u["energy_Wh"]
            )
            qt = var(0, 128800, 289800)
            equal({qt: 1, h: -1} if j else {qt: 1}, -used if j else 289800 - used)
            h = var(0, 128800, 289800)
            if j == len(path) - 1:
                dead = c["road_Wh"][u["dest"]][0]
                le({qt: -1}, -128800 - dead)
                equal({qt: 1, **by[i]}, 289800 + dead)
            else:
                equal({qt: 1, h: -1, **by[i]})
    res = linprog(
        cost,
        A_ub=matrix(ub),
        b_ub=y,
        A_eq=matrix(eq),
        b_eq=z,
        bounds=bounds,
        method="highs",
        options={"presolve": True},
    )
    if not res.success:
        raise RuntimeError(res.message)
    return slots, ins, res.x


def build(pathlist, rate, lpout):
    # Round cumulative charge per duty, then reconcile the integer recourse actions.
    slots, ins, x = lpout
    schedule = {i: [] for i in range(73)}
    tot = np.zeros(73)
    for b, tt, q, sc in slots:
        for i, k in q.items():
            tot[i] += x[k]
    routes = copy.deepcopy(pathlist)
    ac = [0.0] * 73
    for path in routes:
        running = 0
        for j, rr in enumerate(path):
            i = rr["trip"]
            ac[i] = running
            running += tot[i]
    demand = np.zeros((3, 1440), dtype=np.int64)
    for b, tt, q, sc in slots:
        for i, k in q.items():
            n = len(tt)
            avg = x[k] / n
            for m in tt:
                v = round(ac[i] + avg) - round(ac[i])
                ac[i] += avg
                if v:
                    schedule[i].append([m, v])
                    demand[b, m] = 60 * v
    for path in routes:
        qt = 289800
        last = 0
        for j, rr in enumerate(path):
            i = rr["trip"]
            u = t[i]
            qt -= c["road_Wh"][last][u["origin"]] + u["energy_Wh"]
            last = u["dest"]
            rr["q_Wh"] = qt
            rr["minute_Wh"] = schedule[i]
            if j == len(path) - 1:
                qt -= c["road_Wh"][last][0]
                rr["q_d_Wh"] = qt
            qt += sum(q for m, q in schedule[i])
        assert qt == 289800
    packet = copy.deepcopy(p)
    s1 = packet["decisions"]
    s1["routes"] = routes
    s1["charger_kW"] = rate
    energy = [[[] for _ in range(3)] for _ in range(3)]
    s1["scenario_energy_W"] = energy
    for b, (ip, ib) in enumerate(ins):
        pv = math.ceil((x[ip] + 1e-5) * 1000) / 1000
        bat = math.ceil((x[ib] + 1e-5) * 1000) / 1000
        for w in range(3):
            e = 0
            floor = 0
            ceiling = 0
            for bb, tt, q, sc in slots:
                if b != bb or sc[w] is None:
                    continue
                ch, d, dr, g = sc[w]
                for m in tt:
                    gen = math.floor(
                        17 / 12 * c["solar_J_cm2_tenths"][w][m // 10] * pv - 1e-6
                    )
                    gen = max(0, gen)
                    load = int(demand[b, m])
                    direct = min(gen, load)
                    dis = min(load - direct, max(0, round(x[d])))
                    charge = min(gen - direct, math.ceil(x[ch]))
                    pr = direct
                    grid = load - direct - dis
                    if direct + charge + dis + grid:
                        energy[b][w].append([m, direct, charge, dis, grid])
                    e += 361 * charge - 400 * dis
                    floor = min(e, floor)
                    ceiling = max(e, ceiling)
                    bat = max(bat, max(charge, dis) / 500)
            if e < 0:
                need = (-e + 399) // 400
                for row in sorted(
                    energy[b][w], key=lambda r: c["tariff_microEUR_kWh"][r[0] // 60]
                ):
                    less = min(need, row[3])
                    row[3] -= less
                    row[4] += less
                    need -= less
                    if need == 0:
                        break
            e = 0
            floor = 0
            ceiling = 0
            for m, pr, charge, dis, g in energy[b][w]:
                e += 361 * charge - 400 * dis
                floor = min(e, floor)
                ceiling = max(e, ceiling)
            bat = max(bat, max(-floor, ceiling) / (22800 * 400))
            assert e >= 0
        s1["PV_BES_kW_kWh"][b] = [pv, math.ceil((bat + 1e-5) * 1000) / 1000]
    return packet


if __name__ == "__main__":
    if len(sys.argv) == 4:
        seed = json.loads(Path(sys.argv[3]).read_bytes())
        if seed["instance_sha256"] != sha:
            raise ValueError("Incompatible seed")
        routes = seed["decisions"]["routes"]
    else:
        routes = initial()
    win, own = model(routes)
    if len(sys.argv) != 4:
        # Share the depot's charging blocks across the duties that have already arrived.
        for minute, eligible in enumerate(win[0]):
            if eligible:
                own[0][minute] = eligible[(minute // 10) % len(eligible)]
    own[2] = [-1] * 1440
    sol = lp(routes, own, 300)
    pack = build(routes, 300, sol)
    pack["decisions"]["charger_count"] = [1, 1, 0]
    Path(sys.argv[2]).write_text(
        json.dumps(pack, separators=(",", ":")), encoding="utf-8"
    )
