#!/usr/bin/env python3
import os
import time

START = time.monotonic()
SECONDS = int(os.environ["ORTOPIA_SECONDS_LEFT"])
DEADLINE = START + SECONDS
for key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[key] = "2"

import itertools
import json
import math
import sys
import warnings
from fractions import Fraction


def number(x):
    return float(Fraction(x)) if isinstance(x, str) else float(x)


def geometry(x, y, s):
    chords = []
    for l, u, vl, vu in zip(x, x[1:], y, y[1:]):
        a = (vu - vl) / (u - l)
        chords.append((l, u, a, vl - a * l))
    return chords, [(a, v - a * q) for a, v, q in zip(s, y, x)]


def chord(q, pieces):
    for _, u, a, b in pieces:
        if q <= u + 1e-10:
            return a * q + b
    return pieces[-1][2] * q + pieces[-1][3]


def vertices(rows):
    result = []
    for (a, b, c), (u, v, w) in itertools.combinations(rows, 2):
        det = a * v - b * u
        if abs(det) <= 1e-13:
            continue
        q, d = (c * v - b * w) / det, (a * w - c * u) / det
        if any(l * q + m * d > r + 2e-9 for l, m, r in rows):
            continue
        if all(abs(q - p) > 1e-8 or abs(d - h) > 1e-8 for p, h in result):
            result.append((q, d))
    return result


class Model:
    def __init__(self):
        self.ub, self.cost, self.integer, self.rows = [], [], [], []

    def var(self, ub=1.0, cost=0.0, integer=0):
        j = len(self.cost)
        self.ub.append(ub)
        self.cost.append(cost)
        self.integer.append(integer)
        return j

    def row(self, terms, lo, hi):
        coeff = {}
        for j, a in terms:
            coeff[j] = coeff.get(j, 0.0) + a
        self.rows.append(({j: a for j, a in coeff.items() if a != 0.0}, lo, hi))

    def eq(self, terms, rhs=0.0):
        self.row(terms, rhs, rhs)


def main():
    inp, out = sys.argv[1:3]
    with open(inp, encoding="utf-8") as src:
        data = json.load(src)

    n = int(data["hours"])
    links, names = data["links"], data["nodes"]
    caps = {u + "->" + v: number(q) for u, v, _, q in links}
    pumps = [u + "->" + v for u, v, k, _ in links if k == "pump"]
    valves = [u + "->" + v for u, v, k, _ in links if k == "valve"]
    branches = [key.split("->")[1] + "->M" for key in pumps]
    pump, pipe, tank = (data[k] for k in ("pump", "pipe", "tank"))
    demand = list(map(number, data["demand"]))
    price = list(map(number, data["eur_per_kWh"]))
    dt, supply = number(data["step_seconds"]), number(data["supply"])
    bottom, area, d0 = (number(tank[k]) for k in ("bottom", "area", "initial"))
    il, iu = map(number, data["tank_net_lps"])
    hb = dict(zip(names, [tuple(map(number, pair)) for pair in data["head_ranges"]]))
    dl, du = map(number, tank["depth"])
    dl = max(dl, *(hb[k][0] - bottom for k in ("E", "T", "D")))
    du = min(du, *(hb[k][1] - bottom for k in ("E", "T", "D")))
    hlo = max(hb[k][0] for k in ("A", "B", "M"))
    hhi = min(hb[k][1] for k in ("A", "B", "M"))
    ns = int(pump["starts"])
    assert len(pumps) == 2
    assert max(number(pump[k]) for k in ("min_on_seconds", "min_off_seconds")) < dt
    assert all(0 < d <= caps["T->D"] for d in demand)

    factor = dt / (1000.0 * area)
    fixed, variable = map(number, pump["power"])
    pmin, pmax = map(number, pump["limits"])
    pmax = min(pmax, *(caps[k] for k in pumps + branches))
    qcap = min(caps[k] for k in ("R->S", "M->E", "E->T"))
    px, lx = [[number(row[0]) for row in block["knots"]] for block in (pump, pipe)]
    pc, pt = geometry(
        px,
        *[[number(row[i]) for row in pump["knots"]] for i in (1, 2)],
    )
    lc, lt = geometry(
        lx,
        *[[number(row[i]) for row in pipe["knots"]] for i in (1, 2)],
    )
    base = bottom - supply

    # Enumerate the operating modes and their two-dimensional feasible
    # polytopes in aggregate pump flow and tank depth.
    hydraulic = [(0, 0.0, 0.0, [(0.0, 1.0, hhi - bottom), (0.0, -1.0, bottom - hlo)])]
    for k in (1, 2):
        for pl, pu, pa, pb in pc:
            for ll, lu, la, lb in lc:
                lo = max(k * max(pl, pmin), ll)
                hi = min(k * min(pu, pmax), lu, qcap)
                if lo > hi:
                    continue
                lower = [(a, 0.0, b) for a, b in lt]
                lower += [(pa / k, -1.0, pb - base), (0.0, -1.0, hlo - bottom)]
                upper = [(la, 0.0, lb), (0.0, -1.0, hhi - bottom)]
                upper += [(a / k, -1.0, b - base) for a, b in pt]
                rows = [(a - u, b - v, w - c) for a, b, c in lower for u, v, w in upper]
                hydraulic.append((k, lo, hi, rows))

    mod = Model()
    stages = []
    for t, g in enumerate(demand):
        bl, bu = (d0, d0) if t == 0 else (dl, du)
        el = d0 if t == n - 1 else dl
        common = [
            (0.0, 1.0, bu),
            (0.0, -1.0, -bl),
            (factor, 1.0, du + factor * g),
            (-factor, -1.0, -el - factor * g),
        ]
        modes = []
        for k, lower_q, upper_q, hyd in hydraulic:
            lower_q = max(lower_q, g - iu)
            upper_q = min(upper_q, g - il)
            if lower_q > upper_q:
                continue
            rows = common + hyd + [(1.0, 0.0, upper_q), (-1.0, 0.0, -lower_q)]
            pts = vertices(rows)
            if not pts:
                continue
            z = mod.var(cost=price[t] * fixed * k, integer=1)
            lam = [mod.var(cost=price[t] * variable * q) for q, d in pts]
            mod.eq([(z, -1.0)] + [(j, 1.0) for j in lam])
            modes.append(
                dict(
                    k=k,
                    rows=rows,
                    pts=pts,
                    z=z,
                    lam=lam,
                    begin=[d for q, d in pts],
                    end=[d + factor * (q - g) for q, d in pts],
                )
            )
        if not modes:
            raise RuntimeError("No hydraulic mode at period %d" % t)
        mod.eq([(m["z"], 1.0) for m in modes], 1.0)
        stages.append(modes)

    # Link consecutive mode polytopes through tank depth. Arc variables
    # preserve the depth at each shared state and count pump starts.
    start_terms = []
    for t in range(1, n):
        left, right = stages[t - 1], stages[t]
        outgoing = [[] for _ in left]
        incoming = [[] for _ in right]
        for i, m in enumerate(left):
            for j, p in enumerate(right):
                lo = max(min(m["end"]), min(p["begin"])) - 3e-9
                hi = min(max(m["end"]), max(p["begin"])) + 3e-9
                if lo > hi:
                    continue
                z = mod.var()
                h = mod.var(ub=du + 1.0)
                mod.row([(h, 1.0), (z, -lo)], 0.0, math.inf)
                mod.row([(h, 1.0), (z, -hi)], -math.inf, 0.0)
                outgoing[i].append((z, h))
                incoming[j].append((z, h))
                inc = p["k"] - m["k"]
                if inc > 0:
                    start_terms.append((z, inc))
        for modes, arcs, side in ((left, outgoing, "end"), (right, incoming, "begin")):
            for m, arc in zip(modes, arcs):
                mod.eq([(m["z"], -1.0)] + [(z, 1.0) for z, h in arc])
                mod.eq([(j, -d) for j, d in zip(m["lam"], m[side])] + [(h, 1.0) for z, h in arc])
    mod.row(start_terms, -math.inf, 2 * ns)

    best, best_modes = math.inf, None

    def reference(q, x, on):
        w, sel = [0.0] * len(x), [0] * (len(x) - 1)
        if on:
            i = next((i for i, u in enumerate(x[1:]) if q <= u + 1e-10), len(x) - 2)
            f = min(1.0, max(0.0, (q - x[i]) / (x[i + 1] - x[i])))
            w[i], w[i + 1], sel[i] = 1.0 - f, f, 1
        return w, sel

    def export(qs, modes):
        nonlocal best, best_modes
        ks = [stages[t][i]["k"] for t, i in enumerate(modes)]
        q = [float(x) if k else 0.0 for x, k in zip(qs, ks)]
        cost = math.fsum(p * (fixed * k + variable * x) for p, k, x in zip(price, ks, q))
        if not cost < best - 1e-10:
            return False

        depth = [d0]
        for x, g in zip(q, demand):
            depth.append(depth[-1] + factor * (x - g))
        tol = 3e-8
        if min(depth) < dl - tol or max(depth) > du + tol or depth[-1] < d0 - tol:
            return False

        flow = {key: [] for key in caps}
        head = {key: [] for key in names}
        inj = {key: [] for key in names}
        on, starts, stops, gain, pw, ps = ({key: [] for key in pumps} for _ in range(6))
        direction = {key: [] for key in caps}
        fw, fs, drop = [], [], []
        active, used = set(), [0, 0]

        for t, (k, x) in enumerate(zip(ks, q)):
            if any(a * x + b * depth[t] > c + tol for a, b, c in stages[t][modes[t]]["rows"]):
                return False

            before = active.copy()
            if len(active) > k:
                active = set(sorted(active, key=lambda j: (-used[j], j))[:k])
            if len(active) < k:
                active.update(sorted({0, 1} - active, key=lambda j: (used[j], j))[: k - len(active)])

            th = bottom + depth[t]
            if k:
                f = x / k
                lo = max(
                    max(a * x + b for a, b in lt),
                    chord(f, pc) - (th - supply),
                    hlo - th,
                )
                hi = min(
                    chord(x, lc),
                    min(a * f + b for a, b in pt) - (th - supply),
                    hhi - th,
                )
                if lo > hi + tol:
                    return False
                loss = (lo + hi) / 2.0
            else:
                f, loss = 0.0, 0.0
            mh = th + loss

            for j, key in enumerate(pumps):
                s = int(j in active)
                up = int(t > 0 and s and j not in before)
                down = int(t > 0 and not s and j in before)
                on[key].append(s)
                starts[key].append(up)
                stops[key].append(down)
                used[j] += up
                for arc in (key, branches[j]):
                    flow[arc].append(f * s)
                    direction[arc].append(s)
                gain[key].append((mh - supply) * s)
                w, sel = reference(f, px, s)
                pw[key].append(w)
                ps[key].append(sel)

            for key in ("R->S", "M->E", "E->T", "T->D"):
                flow[key].append(demand[t] if key == "T->D" else x)
                direction[key].append(1)

            hs = dict(R=supply, S=supply, A=mh, B=mh, M=mh, E=th, T=th, D=th)
            for name in names:
                if not hb[name][0] - tol <= hs[name] <= hb[name][1] + tol:
                    return False
                head[name].append(hs[name])
                inj[name].append(
                    x if name == "R" else demand[t] - x if name == "T" else -demand[t] if name == "D" else 0.0
                )

            w, sel = reference(x, lx, True)
            fw.append(w)
            fs.append(sel)
            drop.append(loss)

        if max(used) > ns:
            return False

        terminal = {
            key: supply if key in ("R", "S") else bottom + depth[-1]
            for key in names
        }
        decisions = {
            "units": {"flow": "L/s", "head": "m", "tank_depth": "m", "tank_volume": "m^3", "objective": "EUR"},
            "indexing": {
                "operating_periods": "0 through hours-1",
                "tank_states": "0 through hours",
                "head": "operating periods; terminal_head gives state hours",
                "reference": "period, then supplied knot index; range index i joins knots i and i+1",
                "links": "keys are upstream->downstream",
            },
            "pump_on": on,
            "pump_flow": {key: flow[key] for key in pumps},
            "link_flow": flow,
            "head": head,
            "terminal_head": terminal,
            "nodal_injection": inj,
            "tank_depth": depth,
            "tank_volume": [area * d for d in depth],
            "pump_start": starts,
            "pump_stop": stops,
            "valve_open": {key: [1] * n for key in valves},
            "forward_direction": direction,
            "pump_gain": gain,
            "pump_reference_weights": pw,
            "pump_reference_ranges": ps,
            "pipe_forward_head_drop": {"M->E": drop},
            "pipe_reverse_head_drop": {"M->E": [0.0] * n},
            "pipe_forward_reference_weights": {"M->E": fw},
            "pipe_forward_reference_ranges": {"M->E": fs},
            "pipe_reverse_reference_weights": {
                "M->E": [[0.0] * len(pipe["reverse"]) for _ in range(n)]
            },
            "pipe_reverse_reference_ranges": {
                "M->E": [[0] * (len(pipe["reverse"]) - 1) for _ in range(n)]
            },
            "objective": cost,
        }
        result = {
            "instance_sha256": "5f40b8b7f8b53f043ade6876773781030ba10d4ddcbedf1f63ca8b45c42a4718",
            "decisions": decisions,
            "objective": cost,
        }
        with open(out + ".tmp", "w", encoding="utf-8") as dst:
            json.dump(result, dst, separators=(",", ":"), allow_nan=False)
        os.replace(out + ".tmp", out)
        best, best_modes = cost, list(modes)
        return True

    def export_mip(x):
        ids, qs = [], []
        for t, modes in enumerate(stages):
            i = max(range(len(modes)), key=lambda j: x[modes[j]["z"]])
            m = modes[i]
            if x[m["z"]] < 1.0 - 2e-6:
                return None
            w = math.fsum(x[j] for j in m["lam"])
            if w < 1.0 - 2e-6:
                return None
            ids.append(i)
            qs.append(math.fsum(x[j] * q for j, (q, d) in zip(m["lam"], m["pts"])) / w)
        export(qs, ids)
        return ids

    try:
        import numpy as np
    except ImportError:
        np = None

    def polish(ids):
        if ids is None or np is None or DEADLINE - time.monotonic() < 1.0:
            return
        try:
            from scipy.optimize import linprog
        except ImportError:
            return

        a, b, e, f = [], [], [], []
        for t, i in enumerate(ids):
            for u, v, w in stages[t][i]["rows"]:
                row = np.zeros(2 * n + 1)
                row[t], row[n + t] = u, v
                a.append(row)
                b.append(w)
            row = np.zeros(2 * n + 1)
            row[t], row[n + t], row[n + t + 1] = -factor, -1.0, 1.0
            e.append(row)
            f.append(-factor * demand[t])

        bounds = [(0.0, qcap)] * n + [(d0, d0)] + [(dl, du)] * (n - 1) + [(d0, du)]
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            result = linprog(
                [p * variable for p in price] + [0.0] * (n + 1),
                A_ub=a,
                b_ub=b,
                A_eq=e,
                b_eq=f,
                bounds=bounds,
                method="highs",
                options={
                    "threads": 2,
                    "time_limit": 2.0,
                    "primal_feasibility_tolerance": 1e-9,
                    "dual_feasibility_tolerance": 1e-9,
                },
            )
        if result.x is not None:
            export(result.x[:n], ids)

    def grid(step, until):
        # For a fixed destination and hydraulic mode, each predecessor set is
        # an interval. Sparse range minima make the depth-grid dynamic program
        # practical at several resolutions.
        cum = [math.fsum(demand[:t]) for t in range(n + 1)]
        end = math.ceil(cum[-1] / step)
        dq = cum[-1] / end
        lo, hi = [0], [0]
        for t in range(1, n + 1):
            lo.append(end if t == n else math.ceil((cum[t] + (dl - d0) / factor) / dq - 1e-9))
            hi.append(math.floor((cum[t] + (du - d0) / factor) / dq + 1e-9))
        budget = 2 * ns
        dp = np.full((3, budget + 1, 1), np.inf)
        dp[:, 0, 0] = 0.0
        history = []
        ss = np.arange(budget + 1)[:, None]

        for t, modes in enumerate(stages):
            if time.monotonic() > until:
                return None
            X = np.arange(lo[t], hi[t] + 1, dtype=np.int32)
            Y = np.arange(lo[t + 1], hi[t + 1] + 1, dtype=np.int32)
            if not len(Y):
                return None
            nex = np.full((3, budget + 1, len(Y)), np.inf)
            par = np.full(nex.shape, -1, dtype=np.int32)
            temp_depth = d0 + factor * (dq * Y - cum[t])
            price_unit = price[t] * variable * dq
            windows = [[], [], []]

            for i, m in enumerate(modes):
                low = np.zeros(len(Y))
                high = np.full(len(Y), qcap)
                for a, b, c in m["rows"]:
                    aq = a - b * factor
                    rhs = c - b * temp_depth
                    if aq > 1e-13:
                        np.minimum(high, rhs / aq, out=high)
                    elif aq < -1e-13:
                        np.maximum(low, rhs / aq, out=low)
                    else:
                        high[rhs < -1e-9] = -1.0

                L = np.maximum(0, np.ceil(Y - high / dq - 1e-8).astype(np.int32) - lo[t])
                U = np.minimum(len(X) - 1, np.floor(Y - low / dq + 1e-8).astype(np.int32) - lo[t])
                dest = np.flatnonzero(U >= L)
                if len(dest):
                    l, u = L[dest], U[dest]
                    level = np.log2(u - l + 1).astype(np.int32)
                    windows[m["k"]].append((i, dest, l, u - (1 << level) + 1, level))

            for k, win in enumerate(windows):
                if not win or time.monotonic() > until:
                    continue
                cand = np.full(dp.shape, np.inf)
                for p in (0, 1, 2):
                    shift = max(0, k - p) if t else 0
                    if shift <= budget:
                        cand[p, shift:, :] = dp[p, : budget + 1 - shift, :]
                prevk = np.argmin(cand, axis=0)
                value = np.min(cand, axis=0) - price_unit * X
                highest = max(int(f.max()) for _, _, _, _, f in win)
                tab = np.empty((highest + 1, budget + 1, len(X)), dtype=np.int32)
                tab[0] = np.arange(len(X), dtype=np.int32)
                for f in range(1, highest + 1):
                    half = 1 << (f - 1)
                    count = len(X) - (1 << f) + 1
                    left = tab[f - 1, :, :count]
                    right = tab[f - 1, :, half : half + count]
                    tab[f, :, :count] = np.where(value[ss, left] <= value[ss, right], left, right)

                for i, dest, l, r, f in win:
                    left = tab[f[None, :], ss, l[None, :]]
                    right = tab[f[None, :], ss, r[None, :]]
                    pidx = np.where(value[ss, left] <= value[ss, right], left, right)
                    score = value[ss, pidx] + price[t] * fixed * k + price_unit * Y[dest]
                    improve = score < nex[k][:, dest]
                    nex[k][:, dest] = np.where(improve, score, nex[k][:, dest])
                    code = (pidx * 3 + prevk[ss, pidx]) * len(modes) + i
                    par[k][:, dest] = np.where(improve, code, par[k][:, dest])

            if not np.isfinite(nex).any():
                return None
            history.append(par)
            dp = nex

        k, s, j = map(int, np.unravel_index(np.argmin(dp), dp.shape))
        qs, ids = [0.0] * n, [0] * n
        for t in range(n - 1, -1, -1):
            code = int(history[t][k, s, j])
            if code < 0:
                return None
            pair, ids[t] = divmod(code, len(stages[t]))
            pidx, p = divmod(pair, 3)
            qs[t] = dq * (j + lo[t + 1] - pidx - lo[t])
            s -= max(0, k - p) if t else 0
            k, j = p, pidx
        export(qs, ids)
        return ids

    if np is not None and DEADLINE - time.monotonic() > 2.0:
        until = min(DEADLINE - 2.0, time.monotonic() + min(40.0, max(1.0, SECONDS * 0.13)))
        for step in (0.04, 0.009, 0.002):
            if time.monotonic() > until:
                break
            polish(grid(step, until))

    solved = False
    try:
        import gurobipy as gp
        from gurobipy import GRB

        if DEADLINE - time.monotonic() > 3.0:
            with gp.Model("water_schedule") as mip:
                mip.Params.OutputFlag = 0
                mip.Params.Threads = 2
                mip.Params.FeasibilityTol = 1e-9
                mip.Params.IntFeasTol = 1e-9
                mip.Params.MIPGap = 1e-9

                x = [
                    mip.addVar(lb=0.0, ub=u, obj=c, vtype=GRB.BINARY if integer else GRB.CONTINUOUS)
                    for u, c, integer in zip(mod.ub, mod.cost, mod.integer)
                ]
                for coeff, lower, upper in mod.rows:
                    expr = gp.LinExpr(list(coeff.values()), [x[j] for j in coeff])
                    if lower == upper:
                        mip.addConstr(expr == lower)
                    else:
                        if math.isfinite(lower):
                            mip.addConstr(expr >= lower)
                        if math.isfinite(upper):
                            mip.addConstr(expr <= upper)

                if best_modes is not None:
                    mip.update()
                    for i, modes in zip(best_modes, stages):
                        for j, m in enumerate(modes):
                            x[m["z"]].Start = int(i == j)

                def callback(m, where):
                    if where == GRB.Callback.MIPSOL:
                        export_mip(m.cbGetSolution(x))

                mip.Params.TimeLimit = max(0.1, DEADLINE - time.monotonic() - 3.0)
                mip.optimize(callback)
                if mip.SolCount:
                    polish(export_mip(mip.getAttr("X", x)))
                solved = mip.Status == GRB.OPTIMAL and best_modes is not None
    except Exception as exc:
        print(str(exc), file=sys.stderr)

    if not solved and np is not None and DEADLINE - time.monotonic() > 2.0:
        from scipy.optimize import Bounds, LinearConstraint, milp
        from scipy.sparse import coo_matrix

        if math.isfinite(best):
            mod.row([(j, c) for j, c in enumerate(mod.cost) if c], -math.inf, best + 1e-7)
        rr, cc, vv, lower, upper = [], [], [], [], []
        for i, (coeff, l, u) in enumerate(mod.rows):
            lower.append(l)
            upper.append(u)
            for j, a in coeff.items():
                rr.append(i)
                cc.append(j)
                vv.append(a)
        matrix = coo_matrix((vv, (rr, cc)), shape=(len(lower), len(mod.ub))).tocsc()
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            result = milp(
                np.array(mod.cost),
                integrality=np.array(mod.integer),
                bounds=Bounds(np.zeros(len(mod.ub)), np.array(mod.ub)),
                constraints=LinearConstraint(matrix, lower, upper),
                options={
                    "threads": 2,
                    "time_limit": max(0.1, DEADLINE - time.monotonic() - 2.0),
                    "mip_rel_gap": 1e-9,
                    "mip_feasibility_tolerance": 1e-9,
                },
            )
        if result.x is not None:
            polish(export_mip(result.x))

    if best_modes is None:
        raise RuntimeError("No verified feasible schedule was found")


if __name__ == "__main__":
    main()
