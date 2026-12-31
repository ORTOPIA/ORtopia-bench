"""Infinite histories. Exact rational checks are independent of finite iteration tolerances."""

from fractions import Fraction as Q
from common import source


def lin(P, b, r):
    n = len(b)
    M = [[Q(i == j) - r * P[i][j] for j in range(n)] + [b[i]] for i in range(n)]
    for j in range(n):
        p = M[j][j]
        assert p
        M[j] = [x / p for x in M[j]]
        for z in range(n):
            if z != j and M[z][j]:
                m = M[z][j]
                M[z] = [x - m * y for x, y in zip(M[z], M[j])]
    x = [v[-1] for v in M]
    assert all(x[i] == b[i] + r * sum(u * v for u, v in zip(P[i], x)) for i in range(n))
    return x


def solve541(d, i):
    # Only the certificate uses a lookahead. Neither input nor policy has a terminal date.
    T = (5, 6, 7)[i]
    nodes = [int(j == d["root"]) for j in range(len(d["A"]))]
    nr = nv = 0
    for _ in range(T):
        nr += sum(nodes)
        s = sum(n * len(acts) for n, acts in zip(nodes, d["A"]))
        nv += s
        nodes = [s] * len(nodes)
    x = dict(d, T=T, variables=nv, constraints=nr)
    p = source(541, "solver_code/algorithm.py").advance(x, [])["result"]
    if not source(541, "solver_code/verify.py").verify(x, p, [])["passed"]:
        raise ValueError("failed prefix proof")
    w = p["witness"]
    return extend541(x, w)


def extend541(x, w):
    H = len(x["mu"])
    N = len(x["A"])
    beta = Q(x["beta"])
    K = x["K"]
    T = x["T"]
    assert sum(x["mu"]) == x["mass_den"] and min(x["mu"]) >= 0 and 0 < beta < 1
    assert w["tail_rule"] == "always first admissible action" and T == w["horizon"]
    for j in range(N):
        for a in range(len(x["A"][j])):
            assert min(x["c"][j][a]) >= 0
            for h in range(H):
                row = [q for m in K[j][a] for q in m[h]]
                assert min(row) >= 0 and sum(row) == x["kernel_den"]

    def cost(j, a, h):
        return Q(x["c"][j][a][h], x["cost_den"])

    def probs(j, a, h):
        return [Q(t, x["kernel_den"]) for m in K[j][a] for t in m[h]]

    P0 = [probs(j, 0, h) for j in range(N) for h in range(H)]
    c = [cost(j, 0, h) for j in range(N) for h in range(H)]
    first = lin(P0, c, beta)
    second = lin(P0, [2 * d * u - d * d for d, u in zip(c, first)], beta**2)
    actions = iter(bytes.fromhex(w["actions_preorder"]))

    def moments(j, t):
        if t == T:
            return list(zip(first[j * H : (j + 1) * H], second[j * H : (j + 1) * H]))
        a = next(actions)
        assert 0 <= a < len(x["A"][j])
        children = [v for k in range(N) for v in moments(k, t + 1)]
        ans = []
        for h in range(H):
            d = cost(j, a, h)
            row = probs(j, a, h)
            m = d + beta * sum(r * u for r, (u, _) in zip(row, children) if r)
            v = 2 * d * m - d * d + beta**2 * sum(r * q for r, (_, q) in zip(row, children) if r)
            ans.append((m, v))
        return ans

    ans = moments(x["root"], 0)
    assert next(actions, None) is None
    u = sum(Q(z, x["mass_den"]) * v for z, (_, v) in zip(x["mu"], ans))
    cmin = min(v for row in x["c"] for a in row for v in a)
    future = Q(cmin, x["cost_den"]) * beta**T / (1 - beta)
    past = Q(cmin, x["cost_den"]) * (1 - beta**T) / (1 - beta)
    l = Q(w["exact"]) + future * (2 * past + future)
    assert l <= u <= Q(w["infinite_upper"])
    return dict(
        kind="infinite_optimum_bounds",
        score=[float(l), float(u)],
        exact=[str(l), str(u)],
        policy=dict(
            actions_preorder=w["actions_preorder"],
            prefix=T,
            after_prefix="always first admissible action",
        ),
        prefix_optimum=w["exact"],
        tail_first=list(map(str, first)),
        tail_second=list(map(str, second)),
    )
