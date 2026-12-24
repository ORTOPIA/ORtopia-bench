from __future__ import annotations
def solve(data):
    types = data["types"]
    arrival, patience, reward = (data[k] for k in ("arrival_rate", "patience_rate", "reward"))
    bias = {}
    gain = {}
    max_violation = 0.
    recurrence_checks = []
    for i in types:
        la, mu, r = arrival[i], patience[i], reward[i][i]
        assert la > 0 and mu > 0 and r > 0
        b = la * r / (2 * la + mu)
        bias[i], gain[i] = b, la * b
        def h(count):
            return (count // 2) * r + (count % 2) * b
        assert 0 < b < r / 2
        def drift(count):
            down = 0 if count == 0 else count * mu * (h(count - 1) - h(count))
            return la * (h(count + 1) - h(count)) + down
        # The increment of drift when the count increases by 2 is constant
        # within each parity. Checking its sign extends the bound to ALL counts.
        max_violation = max(max_violation, abs(drift(0) - gain[i]), abs(drift(1) - gain[i]),
                            drift(2) - drift(0), drift(3) - drift(1))
        recurrence_checks.append({"type": i, "even_drift_increment": -2 * mu * (r - b),
                                  "odd_drift_increment": -2 * mu * b})
    edge_margin = min(bias[i] + bias[j] - reward[i][j]
                      for k, i in enumerate(types) for j in types[:k])
    max_violation = max(max_violation, -edge_margin)
    assert max_violation < 1e-9
    value = sum(gain.values())
    return {"status": "Optimal", "objective_value": value, "lower_bound": value, "upper_bound": value,
            "policy": {"after_external_event": "a_ii=floor(n_i/2); a_ij=0 for i!=j"},
            "gain_by_type": gain, "singleton_bias_by_type": bias,
            "certificate": {"bias": "h(n)=sum_i(floor(n_i/2)*r_ii+(n_i mod 2)*b_i)",
                            "proof": [
                                "Removing a same-type pair decreases h by its reward. Each different-type pair consumes at least b_i+b_j of bias, greater than its positive reward. Summing over sequential removals covers every feasible action.",
                                "On each type, the no-action CTMC drift equals its gain at counts 0 and 1. The drift decreases with count in each parity class, as given by the negative increments. Thus total drift is at most total gain in every state.",
                                "Integrating the drift and action inequalities, with nonnegative h and initial empty state, bounds expected cumulative reward by total gain times time under any policy. Finite-horizon integrability follows by domination by total Poisson arrivals.",
                                "Under the displayed policy post-action counts are 0 or 1; every inequality is an equality and terminal bias is bounded. Dividing by elapsed time therefore attains the bound in the infinite-horizon criterion."],
                            "min_positive_cross_edge_bias_margin": edge_margin,
                            "parity_checks": recurrence_checks, "max_violation": max_violation}}
