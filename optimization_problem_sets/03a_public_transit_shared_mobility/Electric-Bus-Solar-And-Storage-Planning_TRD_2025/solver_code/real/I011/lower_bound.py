"""Independent lower certificate for the public P0173 empirical case.
Project all feasible links (not just historical duties) onto per-arc Wh
flows and per-time bucket charging by station. Prefix and suffix constraints
retain compulsory work. Within each bucket net power is relaxed, preserving
the three scenario energy inventories and nonnegative tariffs.
"""

from fractions import Fraction as Q
from pathlib import Path
from fractions import Fraction as F
from functools import lru_cache
from scipy.sparse import vstack
import sys, json, math, hashlib
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching
from scipy.sparse import csr_matrix


def model(c, power, step=30):
    assert (
        c["H"] == 1440
        and len(c["leaves"]) == 3
        and len(c["scenario_dates"]) == 3
        and 60 % step == 0
        and step % 10 == 0
    )
    assert all(0 <= p for p in c["tariff_microEUR_kWh"])
    assert c["bus_charge_W"] == 270000 and power in (50, 100, 150, 300)
    # At 450/600kW the per-bus cap remains 270kW, and the count
    # limit is per occupied minute. The 300kW relaxation is valid
    # for them too, at no larger fixed cost.
    T = c["trips"]
    N = len(T)
    tw = c["road_minutes"]
    dw = np.array(c["road_Wh"]) / 1000.0
    adj = np.array(
        [[t["e"] + tw[t["dest"]][u["origin"]] <= u["b"] for u in T] for t in T]
    )
    nf = int(sum(maximum_bipartite_matching(csr_matrix(adj), perm_type="row") < 0))
    assert nf == 5 and not np.any(np.tril(adj))
    hi = c["upper_bus_Wh"] / 1000.0
    lo = c["lower_bus_Wh"] / 1000.0
    pvf = float(Q(c["PVF"]))
    eta = float(Q(c["storage_efficiency"]))
    lim = min(270.0, power)
    rr = []
    cc = []
    vv = []
    rhs = []
    eq = []
    obj = []
    ub = []

    def var(cost=0.0, limit=1.0):
        obj.append(cost)
        ub.append(limit)
        return len(obj) - 1

    def row(items, b=0.0, exact=False):
        for j, a in items:
            if a:
                rr.append(len(rhs))
                cc.append(j)
                vv.append(a)
        rhs.append(b)
        eq.append(exact)

    incoming = [[] for _ in T]
    outgoing = [[] for _ in T]
    energy = [[] for _ in T]
    sessions = [[] for _ in range(3)]
    source = []
    for i, t in enumerate(T):
        r = var(pvf * c["bus_EUR"])
        source.append((r, -1.0))
        incoming[i].append((r, 1.0))
        energy[i].append((r, -(hi - dw[0, t["origin"]] - t["energy_Wh"] / 1000.0)))
        for j in [*np.flatnonzero(adj[i]), N]:
            b = 0 if j == N else t["dest"]
            o = 0 if j == N else T[j]["origin"]
            first = t["e"] + tw[t["dest"]][o]
            last = 1440 if j == N else T[j]["b"]
            cost = dw[t["dest"], o] + (0.0 if j == N else T[j]["energy_Wh"] / 1000.0)
            x = var()
            q = var(limit=hi)
            g = var(limit=hi)
            outgoing[i].append((x, 1.0))
            energy[i].append((q, 1.0))
            row([(x, lo), (q, -1.0)])
            row([(q, 1.0), (x, -hi)])
            row([(g, 1.0), (x, -max(0, min(hi - lo, (last - first) * lim / 60.0)))])
            sessions[b].append((first, last, g, x))
            if j < N:
                incoming[j].append((x, 1.0))
                energy[j].extend([(q, -1.0), (g, -1.0), (x, cost)])
                row([(q, 1.0), (g, 1.0), (x, -hi)])
                row([(q, -1.0), (g, -1.0), (x, cost + lo)])
            else:
                row([(q, -1.0), (x, cost + lo)])
                # The final session can be truncated after reaching the
                # mandate, but an actual solution can overfill the depot.
                row([(q, -1.0), (g, -1.0), (x, cost + hi)])
    row(source, -nf)
    for i in range(N):
        row(incoming[i], 1.0, True)
        row(outgoing[i], 1.0, True)
        row(energy[i])
    for site in range(3):
        count = var(
            pvf * c["charger_cost_EUR"][c["charger_profile_kW"].index(power)],
            math.floor(900 / power),
        )
        solar = var(pvf * c["solar_EUR_kWp"], 1000.0)
        bat = var(pvf * c["storage_EUR_kWh"], 1000.0)
        times = epochs[site] if power > 100 else list(range(0, 1440, 10))
        demand = [var(limit=900.0) for t in times]
        R = sessions[site]
        if not site:
            row([(count, -1.0)], -1.0)
        row(
            [(g, 1.0) for f, l, g, x in R]
            + [
                (z, -((times + [1440])[ti + 1] - times[ti]) / 60.0)
                for ti, z in enumerate(demand)
            ],
            0.0,
            True,
        )
        prev = [None] * 3
        for idx, t in enumerate(times):
            step = (times + [1440])[idx + 1] - t
            dt = step / 60.0
            v = demand[idx]
            row([(v, 1.0), (count, -lim)])
            # A session of duration g/lim can deliver at most lim
            # times its window's intersection with this bucket.
            hits = [
                (x, -lim * max(0, min(t + step, l) - max(t, f)) / step)
                for f, l, g, x in R
                if l > t and f < t + step
            ]
            row([(v, 1.0)] + hits)
            if power <= 100 and idx:
                row(
                    [(g, 1.0) for f, l, g, x in R if l <= t]
                    + [(z, -dt) for z in demand[:idx]]
                )
                row(
                    [(g, 1.0) for f, l, g, x in R if f >= t]
                    + [(z, -dt) for z in demand[idx:]]
                )
            for w in range(3):
                sun = c["solar_J_cm2_tenths"][w][t // 10] * 17 / 12000.0
                direct = var(limit=5000.0)
                ch = var(limit=500.0)
                dis = var(limit=500.0)
                state = var(limit=1000.0)
                grid = var(c["tariff_microEUR_kWh"][t // 60] * dt / 3.0e6, 900.0)
                row([(direct, 1.0), (ch, 1.0), (solar, -sun)])
                row([(v, 1.0), (direct, -1.0), (dis, -1.0), (grid, -1.0)])
                row([(ch, 1.0), (bat, -0.5)])
                row([(dis, 1.0), (bat, -0.5)])
                row(
                    [(state, 1.0), (ch, -eta * dt), (dis, dt / eta)]
                    + ([(bat, -0.5)] if idx == 0 else [(prev[w], -1.0)]),
                    0.0,
                    True,
                )
                row([(state, 1.0), (bat, -0.9)])
                row([(state, -1.0), (bat, 0.1)])
                prev[w] = state
        for v in prev:
            row([(v, -1.0), (bat, 0.5)])
    M = coo_matrix((vv, (rr, cc)), shape=(len(rhs), len(obj))).tocsr()
    e = np.array(eq)
    h = np.array(rhs)
    return np.array(obj), np.array(ub), M[e], h[e], M[~e], h[~e]


D = 1 << 200


def dyadic(x):
    y = math.ldexp(float(x), 200)
    assert y.is_integer() and math.isfinite(y)
    return int(y)


M = math.lcm(*range(1, 11), 1000, 12000, 57)
C = math.lcm(180000000, 5475)


@lru_cache(None)
def recover(x, den=M):
    v = float(x) * den
    assert abs(v - round(v)) < 0.001, (x, den, v)
    return round(v)


def check_dual(mat, y, z):
    c, upper, E, b, U, h = mat
    total = 0
    residual = [recover(x, C) * D * M for x in c]
    for A, rhs, price, ineq in [(E, b, y, False), (U, h, z, True)]:
        assert A.shape == (len(price), len(c)) and len(price) == len(rhs)
        for i, v in enumerate(price):
            pv = dyadic(v)
            assert not ineq or pv <= 0
            if pv == 0:
                continue
            total += pv * recover(rhs[i]) * C * M
            for j in range(A.indptr[i], A.indptr[i + 1]):
                residual[A.indices[j]] -= pv * recover(A.data[j]) * C
    total += sum(w * recover(u) for w, u in zip(residual, upper) if w < 0)
    den = C * M * M * D
    return (total * D**3) // den


# The exact denominator reconstruction and profile reductions are specific to I011.
raw = Path(sys.argv[1]).read_bytes()
if (
    hashlib.sha256(raw).hexdigest()
    != "5f2327b2a72f5023dca8737cc294ca4e5765ad029ea25a0eb58c090c82ac3688"
):
    raise ValueError("Expected P0173 real/I011")
c = json.loads(raw)
t = c["trips"]
tw = c["road_minutes"]
dw = np.array(c["road_Wh"]) / 1000.0
T = t
adj = np.array([[t["e"] + tw[t["dest"]][u["origin"]] <= u["b"] for u in T] for t in T])
n = adj.shape[0]


def ok(b):
    return sum(
        maximum_bipartite_matching(csr_matrix(b), perm_type="row") >= 0
    ) >= n - 5 - int(b.shape == (n - 1, n - 1))


assert ok(adj)
active = adj.copy()
beg = np.ones(n)
end = np.ones(n)
for i, j in zip(*np.nonzero(adj)):
    if not ok(np.delete(np.delete(adj, i, axis=0), j, axis=1)):
        active[i, j] = False
for i in range(n):
    if not ok(np.delete(adj, i, axis=0)):
        end[i] = 0
    if not ok(np.delete(adj, i, axis=1)):
        beg[i] = 0

events = [set(range(0, 1440, 10)) for _ in range(3)]
for i, trip in enumerate(T):
    for j in [*np.nonzero(active[i])[0], *([n] if end[i] else [])]:
        f = trip["e"] + tw[trip["dest"]][0 if j == n else T[j]["origin"]]
        l = 1440 if j == n else T[j]["b"]
        site = 0 if j == n else trip["dest"]
        if f < l:
            events[site].add(f)
            if l != 1440:
                events[site].add(l)
epochs = [sorted(v) for v in events]
ep = [v + [1440] for v in epochs]


def tighten(rate, terminal):

    mat = model(c, rate, 10)
    cc, u, E, b, U, h = mat
    at = 0
    src = []
    for i in range(n):
        src.append(at)
        u[at] = beg[i]
        at += 1
        for j in [*np.nonzero(adj[i])[0], n]:
            if not (end[i] if j == n else active[i, j]):
                u[at : at + 3] = 0
            at += 3
    E = vstack(
        [E, csr_matrix((np.ones(n), (np.zeros(n), src)), shape=(1, len(u)))],
        format="csr",
    )
    b = np.r_[b, 5.0]
    # every used terminal charger requires a positive integer number of chargers
    cols = np.where(
        np.isclose(
            cc, c["charger_cost_EUR"][c["charger_profile_kW"].index(rate)] / 5475
        )
    )[0]

    # Cut conditional SoC upper bounds from forward longest charge recursion
    hi = 289800
    caps = []
    for i, trip in enumerate(T):
        opts = [hi - c["road_Wh"][0][trip["origin"]]] if beg[i] else []
        for j in np.nonzero(active[:, i])[0]:
            bb = T[j]["dest"]
            o = trip["origin"]
            dur = trip["b"] - T[j]["e"] - tw[bb][o]
            opts.append(
                min(
                    hi,
                    caps[j]
                    + (
                        dur * min(rate * 1000, 270000) // 60
                        if terminal & (1 << (bb - 1))
                        else 0
                    ),
                )
                - c["road_Wh"][bb][o]
            )
        caps.append(max(opts) - trip["energy_Wh"])
    cuts = []
    it = 0
    for i, trip in enumerate(T):
        it += 1
        for j in [*np.nonzero(adj[i])[0], n]:
            if u[it]:
                cuts.append({it + 1: 1, it: -caps[i] / 1000.0})
            it += 3
    # assign all link charge explicitly
    from scipy.sparse import hstack

    vi = len(u)
    indices = [{} for _ in range(3)]
    linkeq = []
    linkub = cuts
    it = 0
    for i, trip in enumerate(T):
        it += 1
        for j in [*np.nonzero(adj[i])[0], n]:
            if u[it]:
                f = trip["e"] + tw[trip["dest"]][0 if j == n else T[j]["origin"]]
                l = 1440 if j == n else T[j]["b"]
                site = 0 if j == n else trip["dest"]
                row = {it + 2: -1}
                for ib in range(len(ep[site]) - 1):
                    length = min(l, ep[site][ib + 1]) - max(f, ep[site][ib])
                    if length <= 0:
                        continue
                    row[vi] = 1
                    linkub.append({vi: 1, it: -min(rate, 270) * length / 60})
                    indices[site].setdefault(ib, {})[vi] = 1
                    vi += 1
                linkeq.append(row)
            it += 3
    for site, di in enumerate(indices):
        for ib in range(len(ep[site]) - 1):
            linkeq.append(
                {
                    cols[site] + 3 + ib: -(ep[site][ib + 1] - ep[site][ib]) / 60,
                    **di.get(ib, {}),
                }
            )

    def extra(M, rhs, rows):
        ii, jj, kk = zip(
            *[(i, j, v) for i, row in enumerate(rows) for j, v in row.items()]
        )
        return (
            vstack(
                [
                    hstack([M, csr_matrix((M.shape[0], vi - len(u)))]),
                    coo_matrix((kk, (ii, jj)), shape=(len(rows), vi)),
                ],
                format="csr",
            ),
            np.r_[rhs, np.zeros(len(rows))],
        )

    U, h = extra(U, h, linkub)
    E, b = extra(E, b, linkeq)
    cc = np.r_[cc, np.zeros(vi - len(u))]
    u = np.r_[u, np.full(vi - len(u), 45.0)]

    values = []
    for mode in [terminal]:
        ub = u.copy()
        mask = np.array([True, mode & 1, mode & 2], bool)
        ub[cols[~mask]] = 0
        U1 = vstack(
            [
                U,
                csr_matrix(
                    (-np.ones(sum(mask)), (np.arange(sum(mask)), cols[mask])),
                    shape=(sum(mask), len(u)),
                ),
            ],
            format="csr",
        )
        h1 = np.r_[h, -np.ones(sum(mask))]
        return price((cc, ub, E, b, U1, h1))


def price(mat):
    cc, ub, E, b, U, h = mat
    lp = linprog(
        cc, U, h, E, b, bounds=np.c_[np.zeros_like(ub), ub], method="highs-ipm"
    )
    if not lp.success:
        raise RuntimeError(lp.message)
    dual = check_dual(mat, lp.eqlin.marginals, np.minimum(0.0, lp.ineqlin.marginals))
    return F(dual, D**3)


assert sum(maximum_bipartite_matching(csr_matrix(adj), perm_type="row") < 0) == 5
assert all(x["origin"] and x["dest"] for x in t)
required = sum(x["energy_Wh"] for x in t)
assert required > 5 * (c["upper_bus_Wh"] - c["lower_bus_Wh"])
energy = F(
    required + 6 * (min(c["road_Wh"][0][1:]) + min(x[0] for x in c["road_Wh"][1:])),
    1000,
)
solar = F(sum(sum(row) for row in c["solar_J_cm2_tenths"]) * 17, 12000 * 6 * 3)
energy_lb = min(
    F(min(c["tariff_microEUR_kWh"]), 1000000), F(c["PVF"]) * c["solar_EUR_kWp"] / solar
)
fleet6 = (
    F(c["PVF"]) * (6 * c["bus_EUR"] + min(c["charger_cost_EUR"])) + energy * energy_lb
)

# All profiles with at least 300 kW use the same bus-side power cap.
# For cheaper, lower-powered profiles a weaker network relaxation suffices.
bounds = [fleet6]
for power in (50, 100):
    bounds.append(price(model(c, power, 10)))
for power in (150, 300):
    for stations in (1, 2, 3):
        bounds.append(tighten(power, stations))
# Retain one extra mill of slack before rounding toward minus infinity.
print(math.floor((min(bounds) - F(1, 1000)) * 100) / 100)
