"""Minimax search over descending quotes conditioned on probe counts."""


def model(p):
    x = p["initial_inventory"]
    return (
        x,
        p["demand_slope_lower"] / x,
        p["demand_slope_upper"] / x,
        p["demand_rate_bound"] / x,
        min(5.0, p["minimum_peak_revenue_rate"] / x),
    )


def probe_floor(p, q):
    from fractions import Fraction
    from analytic import demand_floor

    return max(0.0, float(demand_floor(p, Fraction(str(q)))) / p["initial_inventory"] - 1.0e-10)
