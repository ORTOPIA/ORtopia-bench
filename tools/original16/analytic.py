"""Direct continuum calculations, equilibrium validation and full-class bounds."""

from fractions import Fraction as Q
import json
from math import isqrt
from pathlib import Path
from tempfile import TemporaryDirectory
import numpy as np
from flint import arb, ctx
from common import source, blob


def solve474(d, i):
    raw = blob(d)
    result = source(474, "solver_code/source/05_solver.py").solve(raw, 120)
    check = source(474, "solver_code/source/constraint_validation.py").verify(raw, result)
    assert check["passed"]
    e = result["objective_enclosure"]
    return dict(
        kind="continuous_profit_interval",
        score=[e[key] / 10 ** e["decimal_places"] for key in ("lower_integer", "upper_integer")],
        policy={k: v for k, v in result.items() if k != "wall_seconds"},
        independent_value=check["independent_objective_reference"],
    )


def solve496(d, i):
    # Solve one candidate branch. The input does not prescribe the equilibrium.
    case = dict(d, characterization="symmetric_pooling")
    m = source(496, "solver_code/source/05_solver.py")
    v = source(496, "solver_code/source/check_feasibility.py")
    with TemporaryDirectory() as tmp:
        loc = Path(tmp)
        (loc / "case.json").write_bytes(blob(case))
        x = v.read_json(loc / "case.json")
        name = x["metadata"]["instance_id"]
        policy = m.solve(x, name)
        raw = json.dumps(policy, default=m.encode_fraction)
        (loc / "candidate.json").write_text(raw)
        checks = []
        v.evaluate(x, v.read_json(loc / "candidate.json"), name, checks)
    verified = checks[-1]
    gap = Q(verified["maximum_unilateral_gain"])
    assert gap == 0
    return dict(
        kind="verified_pooling_equilibrium",
        score=float(gap),
        policy=json.loads(raw),
        per_firm_profit=verified["per_firm_ex_ante_interval"],
        checks=checks,
    )


def demand_floor(p, price):
    # A maximizer y of revenue exists. At y, lambda(y)>=m/y. For each half of
    # [a,b], bound m/y+K*(y-price) below by its minimum over that half.
    a, b, m, low, high = [
        Q(str(p[k]))
        for k in (
            "price_lower",
            "price_upper",
            "minimum_peak_revenue_rate",
            "demand_slope_lower",
            "demand_slope_upper",
        )
    ]

    def half(left, right, k):
        if k * left**2 >= m:
            return m / left + k * (left - price)
        if k * right**2 <= m:
            return m / right + k * (right - price)
        scale = 10**15
        return Q(isqrt((4 * m * k * scale**2).__floor__()), scale) - k * price

    return max(Q(0), low * (b - price), min(half(a, price, high), half(price, b, low)))


def solve532(d, i):
    from distortion532 import solve

    return solve(d, i)


def solve533(d, i):
    p = d["parameters"]
    ctx.prec = 200

    def A(z):
        r = Q(z)
        return arb(r.numerator) / r.denominator

    w = list(map(Q, p["portfolio_weights"]))
    g = p["ground_norm"]
    M = g["matrix"]
    assert p["wasserstein_order"] == 1 and g["order"] == 1
    n = len(w)
    assert all(M[r][j] == 0 if r != j else M[r][j] > 0 for r in range(n) for j in range(n))
    coords = [abs(v) / Q(M[j][j]) for j, v in enumerate(w)]
    axis = int(np.argmax(coords))
    dual = coords[axis]
    budget = A(dual * Q(p["wasserstein_radius"]))
    mean = A(-sum(v * Q(u) for v, u in zip(w, p["nominal"]["mean"])))
    C = p["nominal"]["covariance"]
    assert np.array_equal(np.array(C), np.array(C).T)
    np.linalg.cholesky(np.array(C))
    variance = sum(w[r] * w[j] * Q(C[r][j]) for r in range(n) for j in range(n))
    dev = A(variance).sqrt()
    tail = A(p["tail_probability"])
    assert dev > 0 and 0 < tail < 1 and budget > 0
    two = arb(2)
    s = two.sqrt()
    z0 = s * (2 * tail).erfcinv()

    def phi(z):
        return (-z * z / 2).exp() / (two * arb.pi()).sqrt()

    def residual(q):
        z = (A(q) - mean) / dev
        return (A(q) - mean) * (tail - (z / s).erfc() / 2) + dev * (phi(z) - phi(z0)) - budget

    start = mean + dev * z0
    lo = Q(str(float(start))) - Q(1, 10**8)
    hi = lo + 1
    assert A(lo) < start
    while residual(hi) < 0:
        hi += 1
    for _ in range(92):
        mid = (lo + hi) / 2
        if A(mid) <= start or residual(mid) < 0:
            lo = mid
        else:
            assert residual(mid) > 0 and A(mid) > start
            hi = mid
    assert A(lo) > start and residual(lo) < 0 < residual(hi)
    return dict(
        kind="gaussian_root_interval",
        score=[float(lo), float(hi)],
        exact=[str(lo), str(hi)],
        width=float(hi - lo),
        dual_norm=str(dual),
        policy=dict(
            axis=axis,
            threshold="exact root q of equation (41)",
            rule="For a<loss<q add (loss-q)/w[axis] to coordinate axis; "
            "otherwise leave the return vector unchanged. a is nominal VaR.",
        ),
    )
