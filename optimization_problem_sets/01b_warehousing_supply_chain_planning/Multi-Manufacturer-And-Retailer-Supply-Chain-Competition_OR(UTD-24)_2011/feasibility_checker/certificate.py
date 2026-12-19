"""Check the continuous clearing interval and unilateral gain proof exactly."""

import numpy as np
from competition475 import DEN, PRICE, Market


def require(condition):
    if not condition:
        raise ValueError("Invalid market clearing certificate")


def verify(d, a, sol):
    require(set(sol) == {"price_ticks", "slope_ticks", "cost_ticks", "scale"})
    require(all(v.dtype.kind in "iu" for v in sol.values()))
    require(sol["price_ticks"].shape == sol["slope_ticks"].shape == (2,))
    require(sol["scale"].shape == () and sol["cost_ticks"].shape == (d["manufacturers"],))
    scale = int(sol["scale"].item())
    lo, hi = map(int, sol["price_ticks"])
    hmin, hmax = map(int, sol["slope_ticks"])
    require(scale == 1 << 42 and 0 < hmin <= hmax and DEN == 1024 and d["products"] == 1)
    market = Market(a)
    require(all(market.checks().values()))
    cap = market.cap * (scale // PRICE)
    costs = [int(c) * (scale // PRICE) for c in market.cost]
    require(costs == list(map(int, sol["cost_ticks"])))
    require(min(costs) < lo < hi < cap and all(c < lo or c > hi for c in costs))
    b, diag, coeff, idx = market.b, market.d, market.e, market.neighbors
    require(0 <= b.min() and b.max() < 13000 and 4000 < diag.min() and diag.max() < 12000)
    require(coeff.min() >= 0 and coeff.sum(axis=0).max() < diag.min())
    require(np.bincount(idx.ravel(), weights=coeff.ravel()).max() < diag.min())

    def residual(left, right, lower, upper):
        x, y = left.copy(), right.copy()
        for row, dest in zip(coeff, idx):
            x -= row * upper[dest]
            y -= row * lower[dest]
        return x, y

    def enclosure(left, right):
        lower = np.zeros_like(diag)
        upper = np.maximum(0, (right + diag - 1) // diag)
        for _ in range(48):
            x, y = residual(left, right, lower, upper)
            new_lower = np.maximum(lower, x // diag)
            new_upper = np.minimum(upper, np.maximum(0, (y + diag - 1) // diag))
            require(np.all(new_lower <= new_upper))
            if np.array_equal(new_lower, lower) and np.array_equal(new_upper, upper):
                break
            lower, upper = new_lower, new_upper
        return lower, upper

    def evaluate(left, right):
        return enclosure(b * scale - DEN * right, b * scale - DEN * left)

    low, high = evaluate(lo, hi)
    u, v = residual(b * scale - DEN * hi, b * scale - DEN * lo, low, high)
    live = u > 0
    require(np.all(live | (v < 0)))
    rhs = live.astype("i8") * DEN * scale
    slope_low, slope_high = enclosure(rhs, rhs)
    require(np.all(slope_low[live] > 0) and not slope_high[~live].any())
    require(hmin <= sum(map(int, slope_low)) <= sum(map(int, slope_high)) <= hmax)
    # A common active set and strict endpoint inequalities isolate one root.
    require(sum(map(int, evaluate(lo, lo)[0])) * scale > hmax * sum(max(0, lo-c) for c in costs))
    require(sum(map(int, evaluate(hi, hi)[1])) * scale < hmin * sum(max(0, hi-c) for c in costs))
    for side in (-1, 1):
        selected = live if side > 0 else ~live
        if not selected.any():
            continue
        z = (u if side > 0 else -v)[selected] // DEN
        w = (DEN * (1 << 24) + diag[selected] - 1) // diag[selected]
        end = cap - lo if side > 0 else hi - min(costs)
        start = int(z.min())
        require(start > 0)
        order = np.argsort(z)
        points = z[order]
        prefix = np.r_[0, np.cumsum(w[order], dtype=np.int64)]
        profit = 0
        # Integrate the slope deficit outwards over all unilateral deviations.
        while start < end:
            stop = min(end, start * 103 // 100 + 1)
            count = int(np.searchsorted(points, stop, side="left"))
            profit += (stop - start) * int(prefix[count])
            margin = hi - min(costs) + (stop if side > 0 else -start)
            require(margin * profit * scale < (1 << 24) * hmin * start**2)
            start = stop
    return dict(passed=True, feasibility_passed=True, official_replay=False,
                category="certificate_verified", verification_scope="published_certificate",
                objective=0.0, objective_sense="min", objective_kind="maximum_unilateral_gain_upper_bound")
