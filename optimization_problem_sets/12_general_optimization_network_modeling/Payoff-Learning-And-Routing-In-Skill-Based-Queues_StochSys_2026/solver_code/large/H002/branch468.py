"""Registered public pilot design and a relaxation of the equal-rate pairing rule."""
from fractions import Fraction


def paired_policy(instance):
    # The frozen pilot needs no rewards at decision time. Keep the finest
    # allowed confidence binning. An observation is counted on completion.
    if (instance["case"], instance["classes"], instance["measurement_time"]) != ("H002", 1000068, 131071):
        raise ValueError("This pilot design is for P0468 H002")
    k = 1118
    return {"seed": 76522029, "observations": k, "pilot": 8 * k, "bin_bits": 12}


def pairing_upper(instance, arrays):
    """Evaluator only. Permit the best matching of every arrival-rate group."""
    import numpy as np
    weight, a, b = (arrays[key].astype(np.int64)
                    for key in ("arrivals", "unknown_line_0", "unknown_line_1"))
    if len(weight) != instance["classes"] or len(a) != len(weight) or len(b) != len(weight):
        raise ValueError("All classes and both servers are required")
    total = 0
    for rate in np.unique(weight):
        selected = weight == rate
        deltas = np.sort(a[selected] - b[selected])
        if len(deltas) % 2 or rate <= 0:
            raise ValueError("An even number of equally weighted types is required")
        # In each pair one class is marked for each server. Uniform marking
        # is the mean of these two choices, so this also bounds the pilot.
        total += int(rate) * (int(b[selected].sum()) + int(deltas[len(deltas) // 2:].sum()))
    # Completions cannot outnumber arrivals, and each assignment has nonnegative reward.
    return Fraction(total, instance["payoff_denominator"])


def certificate_upper(instance, arrays):
    """Upper bound on the certified score, which includes a confidence penalty."""
    ideal = pairing_upper(instance, arrays)
    weight, a, b = (arrays[key].astype("int64") for key in ("arrivals", "unknown_line_0", "unknown_line_1"))
    denominator = instance["payoff_denominator"]
    pilot = Fraction(int((weight * (a + b)).sum()), 2 * denominator)
    delta = Fraction(int((a-b).max() - (a-b).min()), denominator)
    horizon = instance["measurement_time"]
    # For any pairing with clairvoyant rate C, weighted absolute matching
    # gaps sum to 2*(C-pilot). Each coefficient on the verification debit
    # is >= 1/(1+k*delta^2). The pilot lasts >= 8*k. Ignore backlog debt.
    return max(pilot + (ideal - pilot) * max(0, 1 - 2 / (1 + k * delta**2))
               * (1 - Fraction(8*k, horizon)) for k in range(1, (horizon-1)//8 + 1))
