import math

from mpmath import iv

def check(ok, message):
    if not ok:
        raise ValueError(message)

def dedicated(record, data, prop):
    p = data["base_instance"]["parameters"]
    e = prop["evidence"]
    boxes = e["bound_enclosures"]
    g = iv.mpf(p["discount_rate"])
    # For every arrival j, completion time D_j >= arrival time A_j plus its own
    # service S_j. Sum the discounted occupancy credits; arrivals form a renewal
    # process and S_j is independent of A_j. This is a lower bound on this
    # particular dedicated policy; the companion primary certificate bounds its
    # cost above using D_j <= A_j + S_1 + ... + S_j.
    def transform(law, rate):
        return sum(iv.mpf(prob) * iv.exp(-g * iv.mpf(x) / iv.mpf(rate))
                   for x, prob in zip(law["atoms"], law["probabilities"], strict=True))
    choices = [([0, 1], boxes["dedicated_01_upper"][1]), ([1, 0], boxes["dedicated_10_upper"][1])]
    assignment, upper = min(choices, key=lambda entry:entry[1])
    check(upper == prop["upper_bound"], "best upper endpoint not attained by a dedicated policy")
    lower = iv.mpf(0)
    for i, server in enumerate(assignment):
        a = transform(p["renewal"]["arrival"][i], p["system_rates"]["arrival"][i])
        b = transform(p["renewal"]["service"][i][server], p["system_rates"]["service"][i][server])
        lower += iv.mpf(p["holding_costs"][i]) * a * (1-b) / ((1-a) * g * iv.sqrt(p["n"]))
    self_service_lower = math.nextafter(float(lower.a), -math.inf)
    interval = [max(self_service_lower, record["original_optimum_interval"][0]), upper]
    record.update(model_scope="Original Eq. (2.6), actual finite-n two-class two-server queue, infinite discounted holding cost",
                  policy={"kind":"dedicated_nonpreemptive_FCFS", "server_for_each_class_zero_based":assignment, "rule":e["dedicated_rule"]},
                  policy_cost_interval=interval,
                  evaluation="Class i job j has A_j+S_j <= D_j <= A_j+sum_{k<=j}S_k. Renewal-transform summation brackets its infinite-horizon holding cost. Each assigned server accepts every available customer in its own class.",
                  evaluation_evidence={"policy_specific_service_time_lower_bound":self_service_lower, "certified_dedicated_upper":upper,
                                       "n":p["n"],"discount":p["discount_rate"]},
                  additional_evaluated_policy={"rule":e["first_batch_only_rule"],"first_dispatch_controls":e["policy"],
                                               "cost_interval":boxes["first_batch_only_cost"],
                                               "scope":"This alternative can cost more than the certified upper bound on the optimum."})
