"""Registered instances of the continuous-time Poisson pricing model."""

REGISTERED = {"small": 2, "medium": 3, "large": 2}


def generate(tier, j):
    """j is the zero-based archived case index, not a discretization level."""
    if tier not in REGISTERED or not 0 <= j < (4 if tier == "medium" else 3):
        raise ValueError("Unknown scale or case")
    return {
        "id": f"{tier}_{j + 1:02}",
        "scope": "long_run_continuous",
        "arrival_rate_eighths": 6 + j,
        "utility_linear_coefficient_eighths": 33 + j,
        "waiting_cost_quarter_units": 1,
        "service_cap_minutes": 3,
        "empty_initial_workload": True,
        "utility_quadratic": 0.5,
        "price_domain": [0, (33 + j) / 8],
        "model": ("Maximize long-run expected revenue per minute under predictable prices. "
                  "Continuous time, Poisson arrivals, unit-speed service. U(t)=a*t-t^2/2, "
                  "waiting cost c*w. Customers join at equality. The rate and a are in "
                  "eighths, c in quarter units."),
    }


def registered(scale):
    return generate(scale, REGISTERED[scale])
