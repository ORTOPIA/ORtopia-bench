from fractions import Fraction

def check(ok, message):
    if not ok:
        raise ValueError(message)

def reflection(record, data, prop):
    e = prop["evidence"]
    optimal = e["optimal_policy"]
    check(optimal["rule"] and optimal["P"] and 0 <= Fraction(*optimal["contraction"]) < 1, "reflection certificate")
    record.update(model_scope="Original Eq. (7.2), Brownian reduced equivalent workload formulation, all times and admissible controls",
                  policy={"kind":"minimal_oblique_reflection", "parameters":optimal,
                          "full_from_reduced_rule":e["full_from_reduced_rule"],
                          "one_based_full_positions":e["full_from_reduced_positions"]},
                  policy_cost_interval=list(record["original_optimum_interval"]), global_optimal_policy_proved=True,
                  exact_value_expression=e.get("value_formula"), certified_reference_value=prop["value"],
                  evaluation="The minimal adapted oblique regulator is optimal for this REWF (Theorem 7.3). The certified global interval therefore encloses the cost of this very control. The closed-form comparison policy below supplies the upper endpoint; its cost need not equal the optimum.",
                  additional_evaluated_policy=e["upper_policy"])
