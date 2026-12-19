import math

from fractions import Fraction

def check(ok, message):
    if not ok:
        raise ValueError(message)

def outward(q, lower):
    x = float(q)
    if (lower and Fraction(x) > q) or (not lower and Fraction(x) < q):
        return math.nextafter(x, -math.inf if lower else math.inf)
    return x

def ancestor(record, data, prop):
    par = data["base_instance"]["parameters"]
    e = prop["evidence"]
    # An exponential observation with the matching discount rate has the same
    # queue populations after uniform clock rescaling. The integral gains 1/k.
    pairs = e["expected_class_counts_ancestor"]
    weights = [Fraction(h) * Fraction(c) for h, c in zip(par["holding_cost"], data["holding_multipliers"], strict=True)]
    norm = Fraction(par["discount_rate"]) * par["system_index"] * Fraction(data["physical_clock_multiplier"])
    check(len(weights) == len(pairs) and norm > 0 and all(a <= b for a,b in pairs), "queue occupation certificate")
    bounds = [sum((Fraction(pair[i]) * w for pair, w in zip(pairs, weights)), Fraction(0)) / norm for i in (0, 1)]
    evaluated = [outward(bounds[0], True), outward(bounds[1], False)]
    if all(c == 1 for c in data["holding_multipliers"]) and data["physical_clock_multiplier"] == 1:
        # The directly verified joint cost can be tighter than adding separately rounded means.
        joint = e["encoded_intervals"]["ancestor_policy"]
        evaluated = [max(evaluated[0], joint[0]), min(evaluated[1], joint[1])]
    record.update(model_scope="Original Eq. (13), actual finite-r stochastic network, all time, scaled discounted holding cost",
                  policy={"kind":"ancestor_priority_fifo", "rule":e["ancestor_rule"]},
                  policy_cost_interval=evaluated,
                  evaluation="Stationary independent exponential observation of the transient process started from this instance. Multiply each certified expected class population by its actual scaled holding cost; divide by r, the discount coefficient and the common clock multiplier.",
                  evaluation_evidence={"base_case":data["base_instance"]["instance_id"],"expected_class_counts_at_discount_clock":pairs,
                                       "holding_cost_multipliers":data["holding_multipliers"],"clock_multiplier":data["physical_clock_multiplier"],
                                       "class_weighted_cost_interval_exact_rationals":list(map(str,bounds))})
    record["original_optimum_interval"][1] = min(record["original_optimum_interval"][1], evaluated[1])
