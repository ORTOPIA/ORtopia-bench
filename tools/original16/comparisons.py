"""Analytic comparison bounds, separate from holdout means and sampling intervals."""

import numpy as np
from math import log, exp, sqrt
from scipy.optimize import minimize_scalar, brentq


def distribution(d):
    # This objective averages over the hidden, persistent tilt in generate_oracle.
    T, W, w = d["periods"], d["warehouse_units"], d["disposal"]
    b, h, c, I = [np.array(d[f]) for f in ("shortage", "holding", "shipping", "opening_stock")]
    low, up = d["support"]
    span = up - low
    c = c - w
    assert (low, up) == (0.75, 8.5) and min(c) > 0 and min(b - c) > 0
    g = np.linspace(-0.74, 0.74, 513)[:, None]

    def term(mult, final):
        v = c + mult
        prob = np.maximum(0.0, (b - v) / (b + h if final else h + np.maximum(b - v, 0)))
        t = 2 * prob / (1 - g + np.sqrt((1 - g) ** 2 + 4 * g * prob))
        y = low + span * t
        left = span * ((1 - g) * t**2 / 2 + g * t**3 / 3)
        demand = low + span * (0.5 + g / 6)
        val = b * (demand - y + left) + h * left + v * (y if final else y - left)
        val = np.where(v >= b, b * demand, val)
        # Concavity of the minimum in the tilt parameter. Chords integrate below it.
        return 0.5 * (val[:-1] + val[1:]).sum() / (len(g) - 1)

    def lower(mult):
        return (T - 1) * term(mult, False) + term(mult, True) - (c + mult) @ I + (w - mult) * W

    z = minimize_scalar(lambda t: -lower(t), bounds=(0.0, max(b)), method="bounded")
    lo = max(lower(0.0), lower(z.x))

    # A feasible repeated order-up-to policy, even if all stores sell out each day.
    def target(mult):
        prob = np.maximum(0.0, (T * b - c - T * mult) / (T * (b + h) - (T - 1) * c))
        return np.maximum(I, low + span * prob)

    budget = (W + I.sum() - 1e-7) / T
    price = (
        brentq(lambda t: target(t).sum() - budget, 0.0, max(b))
        if target(0.0).sum() > budget
        else 0.0
    )
    y = target(price)
    assert min(y - I) >= 0 and T * y.sum() - I.sum() <= W and min(y) >= low and max(y) <= up
    left = (y - low) ** 2 / (2 * span)
    lost = (low + up) / 2 - y + left
    shipments = T * y - (T - 1) * left - I
    hi = T * (b @ lost + h @ left) + c @ shipments + w * W
    from scipy.optimize import minimize

    def cautious(y):
        # If stock runs out, allocate in store order, clipping to remaining stock.
        # The unlimited counterpart ships y-I then min(y,D) every day.
        t = (y - low) / span
        left = span * t * t / 2
        mean = y - left
        second = low**2 + 2 * low * span * (t - t * t / 2) + span**2 * (t * t - 2 * t**3 / 3)
        variance = second - mean**2
        persistent = (span * (0.5 * t * t - t**3 / 3)) ** 2 * 0.74**2 / 3
        demand_var = (T - 1) * np.sum(variance + (T - 2) * persistent)
        orders = y - I + (T - 1) * mean
        over = orders.sum() - W
        plus = 0.5 * (sqrt(max(0.0, demand_var) + over**2) + over)
        return T * (b @ ((low + up) / 2 - mean) + h @ left) + c @ orders + w * W + max(b - c) * plus

    opt = minimize(cautious, y, method="L-BFGS-B", bounds=[(max(z, low), up) for z in I])
    method = "stock dual and repeated order-up-to"
    if opt.fun < hi:
        y = opt.x
        hi = cautious(y)
        method += " clipped in store order"
    assert min(y - I) >= 0 and min(y) >= low and max(y) <= up
    return dict(
        method=method,
        multiplier=z.x if lower(z.x) > lower(0.0) else 0.0,
        targets=y,
        score=[lo - 1.0e-6, hi + 1.0e-6],
    )


def calls(d):
    p = d["parameters"]
    a = p["arrival"]["intensity"]
    t = p["initial_state"]["tau"]
    r = -log(p["discount_factor"])
    calls = p["initial_state"]["calls"]
    hi = sum(item is not None and item["priority"] == "urgent" for item in calls) * exp(-r * t)
    assert p["laws"]["call_priority"]["urgent"] == ["urgent"] and r > 0
    urgent = p["laws"]["call_priority"]["probabilities"]["urgent"]
    period = a["period"]
    # Every late penalty can be charged once to a call. Its starting transition
    # time is no earlier than that call's arrival time.
    for day in range(0, p["horizon"], period):
        for j, rate in enumerate(a["aggregate_rates"]):
            start = max(t, day + a["time_starts"][j])
            end = min(p["horizon"], day + a["time_starts"][j + 1])
            if start < end:
                hi += rate * urgent * (exp(-r * start) - exp(-r * end)) / r
    return dict(method="discounted urgent arrivals", score=[0.0, hi + 1.0e-7])
