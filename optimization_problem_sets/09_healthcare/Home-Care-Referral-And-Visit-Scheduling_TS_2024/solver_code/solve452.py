"""Solve and certify the two-stage single-class, single-region home care instances.

The LP finds a candidate dual basis. Verify that basis over the rationals
against all original actions, then minimize the observed-state objective.
Requires SciPy.
"""

import json, sys
from fractions import Fraction as F
from pathlib import Path
from itertools import product
from scipy.optimize import linprog


def Q(x):
    return F(str(x))


def linear(A, b):
    n = len(b)
    assert len(A) == n and all(len(v) == n for v in A)
    H = [[F(z) for z in row] + [F(q)] for row, q in zip(A, b)]
    for j in range(n):
        i = next(i for i in range(j, n) if H[i][j])
        H[j], H[i] = H[i], H[j]
        H[j] = [z / H[j][j] for z in H[j]]
        for i in range(n):
            if i != j:
                H[i] = [z - H[i][j] * u for z, u in zip(H[i], H[j])]
    return [v[-1] for v in H]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def solve(d):
    assert (
        d["K"] == d["L"] == 1
        and d["h"] == [1]
        and d["first_visit_target"] == [2]
        and d["max_visits"] == [2]
        and d["x_max"][1] == [[[0, 0]]]
    )
    A, B = d["x_max"][0][0][0]
    Y = d["y_max"][0][0]
    M = d["M"]
    g = Q(d["gamma"])
    eps = Q(d["epsilon"])
    e = Q(d["service_time"][0])
    ulimit = Q(d["overtime_limit"])
    shift = Q(d["shift_length"])
    tr = Q(d["travel_time"][0][1]) + Q(d["travel_time"][1][0])
    prob = list(map(Q, d["visit_count_pmf"][0]))
    assert prob[0] == 0 and sum(prob) == 1
    cont = prob[2]
    law = d["arrival_laws"][0][0]
    assert law["family"] == "finite_pmf"
    pm = list(map(Q, law["probabilities"]))
    assert sum(pm) == 1
    mu = sum(i * z for i, z in enumerate(pm))
    w = d["weights"]
    R = Q(w["rejection"]) * (1 + cont) * e
    Z = Q(w["diversion"]) * e
    U = Q(w["overtime"])
    L = Q(w["travel"])
    assert (
        U > 0
        and L > 0
        and [R, Z, U, L, mu]
        == [
            Q(z)
            for z in (
                d["derived"]["R"][0],
                d["derived"]["Z"][0],
                d["derived"]["U"],
                d["derived"]["Q"],
                d["derived"]["arrival_mean"][0][0],
            )
        ]
    )

    def state(s):
        return (*s["x"][0][0][0], s["y"][0][0])

    obs = state(d["observed_state"])
    # Position 2 always has zero occupancy, zero next-state coefficient and zero RHS.
    rows = {}
    for x, y, a in product(range(A + 1), range(B + 1), range(Y + 1)):
        for now in range(a + 1):
            for later in range(a - now + 1):
                refuse = a - now - later
                next_y = (x + now) * cont
                # Every action has a least travel time and least overtime. Other times only increase cost.
                for z in range(x + y + now + 1):
                    served = x + y + now - z
                    if served > M:
                        continue
                    for active in (0, 1):
                        if served > M * active:
                            continue
                        travel = max(0, tr - M * (1 - active))
                        extra = max(0, e * served + travel - shift)
                        if extra > ulimit:
                            continue
                        c = R * refuse + Z * z + U * extra + L * travel
                        row = (1 - g, x - g * later, y - g * next_y, a - g * mu)
                        rows[x, y, a, now, later, z, active] = (row, c, (1, later, next_y, mu))

    # The continuous choices have their minimum travel and overtime already.
    # The LP only locates a support. All subsequent checks are exact.
    rhs = [1, eps, eps, mu]
    keys = list(rows)
    A = [[float(v) for v in rows[i][0]] for i in keys]
    costs = [float(rows[i][1]) for i in keys]
    result = linprog(
        [-float(v) for v in rhs],
        A_ub=A,
        b_ub=costs,
        bounds=[(None, None)] + [(0, None)] * 3,
        method="highs-ds",
    )
    if not result.success:
        raise RuntimeError(result.message)
    ids = [i for i, weight in zip(keys, result.ineqlin.marginals) if weight < -1e-9]
    assert len(ids) == 4
    matrix = [rows[i][0] for i in ids]
    cost = [rows[i][1] for i in ids]
    rhs = [1, eps, eps, mu]
    mass = linear(list(zip(*matrix)), rhs)
    policy = linear(matrix, cost)
    assert min(mass) > 0 and min(policy[1:]) >= 0
    assert dot(mass, cost) == dot(policy, rhs)
    assert all(dot(mass, r) == b for r, b in zip(zip(*matrix), rhs))
    assert all(dot(policy, v) <= c for v, c, nxt in rows.values())
    # Since every selected mass is strictly positive, complementary slackness forces all
    # optimal policies to satisfy the four independent equalities solved above.
    daily = {i: c + g * dot(policy, nxt) for i, (v, c, nxt) in rows.items() if i[:3] == obs}
    minimum = min(daily.values())

    chosen = min(daily, key=lambda z: (daily[z], z))
    assert daily[chosen] == minimum

    def action(idx):
        x, y, a, now, later, z, active = idx
        served = x + y + now - z
        travel = max(0, tr - M * (1 - active))
        hours = e * served + travel
        return dict(
            r=[[a - now - later]],
            n=[[[now]], [[later]]],
            z=[[z]],
            o=[[0]],
            w=[active],
            f=[d["travel_time"][0][1]],
            q=float(travel),
            g=float(hours),
            u=float(max(0, hours - shift)),
        )

    def state_dict(idx):
        x, y, a = idx[:3]
        return dict(x=[[[[x, y]]], [[[0, 0]]]], y=[[a]])

    atoms = [
        dict(weight=float(u), state=state_dict(i), action=action(i)) for i, u in zip(ids, mass)
    ]
    eta, t1, t2, rho = map(float, policy)
    variables = dict(
        beta=atoms, eta=eta, tau=[[[[t1, t2]]], [[[0, 0]]]], rho=[[rho]], **action(chosen)
    )
    result = dict(
        variables=variables,
        instance_id=d["metadata"]["instance_id"],
        objective_value=float(minimum),
    )
    certificate = dict(
        master=str(dot(mass, cost)),
        exact=str(minimum),
        state_action_rows=len(rows),
        daily_actions=len(daily),
        effective_policy=list(map(str, policy)),
        basis=ids,
        masses=list(map(str, mass)),
    )
    return result, certificate


if __name__ == "__main__":
    source, target = map(Path, sys.argv[1:3])
    result, _ = solve(json.loads(source.read_bytes()))
    target.write_text(json.dumps(result, allow_nan=False), encoding="utf8")
