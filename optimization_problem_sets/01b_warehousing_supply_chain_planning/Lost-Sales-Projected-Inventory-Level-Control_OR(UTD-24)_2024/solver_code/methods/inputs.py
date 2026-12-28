"""Registered average-cost lost-sales instances with nonnegative real orders."""

REGISTERED = {"small": 1, "medium": 3, "large": 1}


def lost_spec(tier, i):
    """Build the original law from integer thousandths, without float drift."""
    if tier not in REGISTERED or not 0 <= i < (4 if tier == "medium" else 3):
        raise ValueError("Unknown scale or case")
    weights = (190 + 35 * i, 370 - 25 * i, 440 - 10 * i)
    return {
        "case": f"{tier}_{i + 1:02}",
        "scope": "long_run_continuous",
        "lead_time": 1,
        "initial_inventory": 0,
        "order_domain": "nonnegative_real",
        "demand_process": "iid",
        "model": ("Minimize long-run expected average cost per period over all admissible "
                  "orders, and separately minimize it over constant PIL targets U>=0. "
                  "Decide after receipt and before demand. Start empty and charge periods "
                  "1 onward. Lost demand is not backlogged."),
        "demand": [0, 1, 2],
        "masses": [w / 1000 for w in weights],
        "holding": (100 + 23 * i) / 100,
        "lost": (360 + 37 * i) / 100,
    }


def registered(scale):
    return lost_spec(scale, REGISTERED[scale])
