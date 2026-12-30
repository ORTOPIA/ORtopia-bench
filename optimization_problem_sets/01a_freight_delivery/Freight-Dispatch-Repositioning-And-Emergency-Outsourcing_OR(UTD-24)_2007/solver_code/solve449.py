"""Solve and certify the finite-horizon dispatch model on the supplied load trajectory.

All period LPs are minimum-cost flows with integer supplies and capacities.
Any optimum must satisfy complementarity with the selected dual, including
when several integral dispatches give the same stage objective.
Requires NumPy and SciPy.
"""

from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path
import json, sys

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix


def Q(v):
    return F(str(v))


S = 10**6


def arcs(d, t, n, R):
    C = d["dispatch_costs"]
    if isinstance(C, list):
        for i in range(n):
            for j in range(n):
                for m, z in enumerate(C[t][i][j]):
                    cap = R + 1 if not m else d["load_realizations"][t][i][j][m]
                    assert (Q(z) * S).denominator == 1
                    if cap:
                        yield i, n + j, cap, int(Q(z) * S), m
        slopes = (d["policy"]["continuation_slopes"] + [d["policy"]["terminal_slopes"]])[t]
        for j in range(n):
            for u, z in enumerate(slopes[j]):
                assert (Q(z) * S).denominator == 1
                yield n + j, 2 * n, 1, int(Q(z) * S), u
    else:
        s = C["stages"][t]
        for i in range(n):
            for j in range(n):
                base = C["remote_cost"]
                mod = C["remote_cost_modulus"]
                c = s["idle_cost"][i] if i == j else base + (17 * i + 31 * j + 7 * t) % mod
                yield i, n + j, R + 1, c, 0
                if j in ((i - 1) % n, (i + 1) % n):
                    m = int(j == (i + 1) % n)
                    c = s["local_loaded_cost"][i][m]
                    cap = s["local_loaded_limit"][i][m]
                else:
                    c = base + (17 * i + 31 * j + 7 * t + 11) % mod
                    cap = C["remote_load_limit"]
                if cap:
                    yield i, n + j, cap, c, 1
        for j in range(n):
            for u in range(R):
                c = s["marginal_intercept"][j] + u * s["marginal_increment"][j]
                yield j + n, 2 * n, 1, c, u


def stage(d, t, state):
    n = len(state)
    R = d["fleet_size"]
    edges = list(arcs(d, t, n, R))
    rows = []
    cols = []
    coeff = []
    costs = []
    limits = []
    for k, (i, j, cap, c, m) in enumerate(edges):
        if i < n:
            rows.extend([i, j])
            cols.extend([k, k])
            coeff.extend([1, 1])
        else:
            rows.append(i)
            cols.append(k)
            coeff.append(-1)
        costs.append(c)
        limits.append((0, cap))
    M = coo_matrix((coeff, (rows, cols)), shape=(2 * n, len(edges))).tocsr()
    result = linprog(costs, A_eq=M, b_eq=list(state) + n * [0], bounds=limits, method="highs-ds")
    if not result.success:
        raise RuntimeError(result.message)
    prices = list(map(round, result.eqlin.marginals))
    assert all(abs(x - y) < 1e-6 for x, y in zip(prices, result.eqlin.marginals))
    s = dict(
        current_state=list(state),
        dual_origin=prices[:n],
        dual_destination=prices[n:],
        stage_objective=round(result.fun),
        period=t + 1,
    )
    left = s["dual_origin"]
    right = s["dual_destination"]
    dual = sum(x * y for x, y in zip(left, s["current_state"]))
    bounds = defaultdict(lambda: [0, 0])
    for i, j, cap, c, m in arcs(d, t, n, R):
        rc = c - left[i] - right[j - n] if j != 2 * n else c + right[i - n]
        dual += min(rc, 0) * cap
        if rc > 0:
            continue
        if rc < 0:
            bounds[i, j][0] += cap
        bounds[i, j][1] += cap
    assert dual == s["stage_objective"]
    incoming = defaultdict(list)
    outgoing = defaultdict(list)
    for i, j in bounds:
        if j != 2 * n:
            incoming[j].append((i, j))
            outgoing[i].append((i, j))
    intervals = [(outgoing[i], z, z) for i, z in enumerate(s["current_state"])]
    for j in range(n):
        intervals.append((incoming[n + j], *bounds[n + j, 2 * n]))
    remaining = {key: ab for key, ab in bounds.items() if key[1] != 2 * n}
    seen = {}
    leaves = 0

    def rec(limits):
        nonlocal leaves
        while True:
            changed = False
            for vars, need, capacity in intervals:
                lo = sum(limits[z][0] for z in vars)
                hi = sum(limits[z][1] for z in vars)
                if hi < need or lo > capacity:
                    return
                for z in vars:
                    a, b = limits[z]
                    a1 = max(a, need - hi + b)
                    b1 = min(b, capacity - lo + a)
                    if a1 > b1:
                        return
                    if (a, b) != (a1, b1):
                        limits[z] = (a1, b1)
                        changed = True
            if not changed:
                break
        for z, (a, b) in limits.items():
            if a == b:
                continue
            for q in range(a, b + 1):
                branch = limits.copy()
                branch[z] = (q, q)
                rec(branch)
            return
        leaves += 1
        post = tuple(sum(limits[z][0] for z in incoming[n + j]) for j in range(n))
        if post not in seen:
            seen[post] = limits

    rec(remaining)

    # Parallel movement modes have identical endpoints. Saturate negative
    # reduced costs and fill the zero-cost arcs with the remaining flow.
    records = []
    for dest, assignment in seen.items():
        qty = {ij: a for ij, (a, _) in assignment.items()}
        selected = []
        immediate = 0
        for i, j, cap, c, m in edges:
            if i >= n:
                continue
            rc = c - left[i] - right[j - n]
            value = cap if rc < 0 else (min(cap, qty[i, j] - bounds[i, j][0]) if rc == 0 else 0)
            if value > 0:
                selected.append([i, j - n, m, value])
                immediate += value * c
                if rc == 0:
                    qty[i, j] -= value
        info = dict(
            **s,
            positive=selected,
            dispatch_cost=immediate,
            r_next=list(dest),
            continuation_value=dual - immediate
        )
        assert primal(d, t, state, info) == immediate
        records.append(info)
    assert records and leaves >= len(records)
    return records


def primal(d, t, state, s):
    n = len(state)
    R = d["fleet_size"]
    edges = list(arcs(d, t, n, R))
    direct = {(i, j - n, l): (cap, c) for i, j, cap, c, l in edges if i < n}
    slopes = [[] for _ in range(n)]
    for i, j, cap, c, m in edges:
        if i >= n:
            assert j == 2 * n and cap == 1
            slopes[i - n].append(c)
    assert all(slope == sorted(slope) and len(slope) == R for slope in slopes)
    sent = [0] * n
    post = [0] * n
    cost = 0
    seen = set()
    for i, j, m, w in s["positive"]:
        assert (i, j, m) not in seen
        seen.add((i, j, m))
        cap, c = direct[i, j, m]
        assert type(w) is int and 0 < w <= cap
        sent[i] += w
        post[j] += w
        cost += w * c
    assert tuple(sent) == state and post == s["r_next"] and s["dispatch_cost"] == cost
    cont = sum(sum(row[:v]) for row, v in zip(slopes, post))
    assert cont == s["continuation_value"] and (cont + cost) == s["stage_objective"]
    return cost


def solve(d):
    small = isinstance(d["dispatch_costs"], list)
    scale = S if small else 1
    # First construct the forward policy. Break ties using the current slopes,
    # then the immediate movement cost, never a future load.
    chosen = []
    state = tuple(d["initial_state"])
    path = {}
    for t in range(d["horizon"]):
        rows = stage(d, t, state)
        path[t, state] = rows
        intercept = (
            [
                s[0]
                for s in (d["policy"]["continuation_slopes"] + [d["policy"]["terminal_slopes"]])[t]
            ]
            if small
            else d["dispatch_costs"]["stages"][t]["marginal_intercept"]
        )
        row = min(
            rows,
            key=lambda s: (
                sum(v * Q(w) for v, w in zip(s["r_next"], intercept)),
                s["dispatch_cost"],
                tuple(s["r_next"]),
            ),
        )
        chosen.append(row)
        state = tuple(row["r_next"])
    # Independently propagate every stage-optimal outcome to certify the
    # best attainable realized cost. Actions still follow the forward rule.
    front = {tuple(d["initial_state"]): {0}}
    counts = []
    for t in range(d["horizon"]):
        nxt = defaultdict(set)
        for state, totals in front.items():
            rows = path[t, state] if (t, state) in path else stage(d, t, state)
            for s in rows:
                nxt[tuple(s["r_next"])].update(total + s["dispatch_cost"] for total in totals)
        counts.append(len(nxt))
        front = nxt
    possible = sorted(set.union(*front.values()))
    total = sum(row["dispatch_cost"] for row in chosen)
    assert total == min(possible)
    value = F(total, scale)
    candidate = dict(instance_id=d["metadata"]["instance_id"], objective_value=float(value))
    loc = d["locations"]
    n = len(loc)
    if small:
        X = []
        R = d["fleet_size"]
        m = d["load_type_count"] + 1
        for row in chosen:
            x = [[[0] * m for _ in loc] for _ in loc]
            for i, j, l, v in row["positive"]:
                x[i][j][l] = v
            z = [[int(u < qty) for u in range(R)] for qty in row["r_next"]]
            X.append(
                dict(
                    period=row["period"],
                    x=x,
                    z=z,
                    r_next=row["r_next"],
                    dispatch_cost=row["dispatch_cost"] / scale,
                    continuation_cost=row["continuation_value"] / scale,
                    stage_objective=row["stage_objective"] / scale,
                )
            )
        candidate["variables"] = dict(locations=loc, initial_state=d["initial_state"], stages=X)
    else:
        X = []
        for row in chosen:
            s = {k: v for k, v in row.items() if k not in ("positive", "transfers")}
            s["x"] = dict(encoding="positive_origin_destination_mode_flows", values=row["positive"])
            s["z"] = dict(encoding="unit_prefix_by_destination", counts=row["r_next"])
            X.append(s)
        candidate["variables"] = dict(
            locations=loc, initial_state=d["initial_state"], stages=X, complete_horizon=True
        )

    return candidate, dict(
        exact=str(value), all_costs=[str(F(u, scale)) for u in possible], states_per_stage=counts
    )


if __name__ == "__main__":
    source, dest = map(Path, sys.argv[1:3])
    res, _ = solve(json.loads(source.read_bytes()))
    dest.write_text(json.dumps(res, allow_nan=False), encoding="utf8")
