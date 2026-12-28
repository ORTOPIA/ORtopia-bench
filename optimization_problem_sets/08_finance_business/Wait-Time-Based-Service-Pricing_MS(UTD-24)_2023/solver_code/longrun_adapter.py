"""Glue for the continuous pricing result and the public checker."""
import longrun509 as model

SCOPE = "long_run_expected_revenue_per_minute"
VALUE_TYPE = "certified_optimum_interval"
STATUS = "analytic_global_optimum_certified"


def _record(data, digest, variables, proof):
    lo, hi = model.bounds(proof)
    return dict(problem_id="P0509", instance_id=data["id"], instance_sha256=digest,
                status=STATUS, objective_sense="max", objective_scope=SCOPE,
                variables=variables, objective_value=None,
                reference_evaluation=dict(value=[lo, hi], value_type=VALUE_TYPE,
                                          value_scope=SCOPE, certificate=proof),
                benchmark=dict(type="optimal", sense="max", scope=SCOPE,
                               lower_bound=lo, upper_bound=hi,
                               evidence={"basis": "Unique Bellman root, optimal feedback and rational residual enclosure",
                                         "source": "solver_code/longrun509.md"}))


def solve(data, digest):
    result = model.solve(data)
    return _record(data, digest, result["variables"], result["proof"])


def recognizes(data, v):
    return ("utility_linear_coefficient_eighths" in data
            and v.get("rule") == model.RULE)


def verify(data, digest, row):
    ev = row.get("reference_evaluation")
    proof = ev["certificate"] if ev is not None else model.solve(data)["proof"]
    model.verify(data, row["variables"], proof)
    expected = _record(data, digest, row["variables"], proof)
    _check_fields(expected, row)
    return dict(objective_sense="max", objective_scope=SCOPE,
                verified_objective_interval=model.bounds(proof), objective_kind=VALUE_TYPE,
                verified_policy_match=True, verification_scope="All predictable prices and continuous workload",
                numerical_enclosure_verified=True)


def _check_fields(expected, row):
    if row.get("instance_id") != expected["instance_id"]:
        raise ValueError("Expected the input case identifier")
    for key, value in row.items():
        if key not in expected or value != expected[key]:
            raise ValueError(f"Inconsistent long-run decision or evaluation: {key}")
