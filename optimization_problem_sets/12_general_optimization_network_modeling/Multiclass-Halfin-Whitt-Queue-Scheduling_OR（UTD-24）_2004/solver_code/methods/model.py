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

def diffusion(record, data, prop):
    e = prop["evidence"]
    rat = [Fraction(x) for x in e["fixed_policy_cost_endpoints_rational"]]
    bracket = [outward(rat[0], True), outward(rat[1], False)]
    recorded = [e["fixed_policy_cost_lower_bound"], e["fixed_policy_cost_upper_bound"]]
    check(recorded[0] <= rat[0] <= rat[1] <= recorded[1], "diffusion outward enclosure")
    record.update(model_scope="Original Eqs. (16)-(20), full-state diffusion scheduling, infinite discounted horizon",
                  policy={"kind":e["policy"]["kind"],"waiting_class_zero_based":e["policy"]["waiting_class_zero_based"],
                          "rule":e["state_action_rule"]},
                  policy_cost_interval=bracket,
                  global_optimal_policy_proved=e["policy_proved_optimal"],
                  certified_reference_value=prop["value"], exact_value_expression=e["analytic_value"],
                  evaluation="Full-state fixed waiting-class diffusion policy. Rational Gaussian bounds and a pathwise drift comparison enclose its original infinite-horizon cost.",
                  evaluation_evidence={"policy_cost_rational_interval":e["fixed_policy_cost_endpoints_rational"],
                                       "fixed_policy_cost_identity":e["fixed_policy_cost_identity"],
                                       "optimal_value_identity":e["optimal_value_identity"]})
