"""Glue for the two average-cost inventory objectives and the public checker."""
from fractions import Fraction
import longrun519 as model

SCOPE = "long_run_expected_cost_per_period_all_policies"
VALUE_TYPE = "exact_optimum"
STATUS = "exact_optimal"


def _record(data, digest, variables, proof, pil):
    g = proof["value"]
    return dict(problem_id="P0519", instance_id=data["case"], instance_sha256=digest,
                status=STATUS, objective_sense="min", objective_scope=SCOPE,
                variables=variables, objective_value=float(Fraction(g)), objective_exact=g,
                reference_evaluation=dict(value=g, value_type=VALUE_TYPE, value_scope=SCOPE,
                                          certificate=proof, pil=pil),
                benchmark=dict(type="optimal", sense="min", scope=SCOPE, value=g,
                               lower_bound=g, upper_bound=g,
                               fixed_target_PIL=dict(type="optimal", sense="min",
                                                     value=pil["value"], target=pil["target"]),
                               evidence={"basis": "Average-cost Bellman certificate and PIL supporting inequalities",
                                         "source": "solver_code/longrun519.md"}))


def solve(data, digest):
    result = model.solve(data)
    if result["proof"]["value"] != result["value"]:
        raise ValueError("Inconsistent policy objective")
    return _record(data, digest, result["variables"], result["proof"], result["pil"])


def recognizes(data, v, row):
    ev = row.get("reference_evaluation") or {}
    proof = ev.get("certificate") if isinstance(ev, dict) else None
    return (row.get("status") == STATUS or "benchmark" in row
            or (isinstance(proof, dict) and "bias" in proof)
            or (v.get("all_policy_rule") == model.ALL_RULE and v.get("pil_rule") == model.PIL_RULE
                and not ev and v == model.solve(data)["variables"]))


def verify(data, digest, row):
    ev = row.get("reference_evaluation")
    if ev is None:
        result = model.solve(data)
        proof, pil = result["proof"], result["pil"]
    else:
        proof, pil = ev["certificate"], ev["pil"]
    model.verify(data, row["variables"], proof, pil)
    expected = _record(data, digest, row["variables"], proof, pil)
    _check_fields(expected, row)
    g = proof["value"]
    return dict(objective_sense="min", objective_scope=SCOPE, objective_kind=VALUE_TYPE,
                objective_exact=g, objective_value=float(Fraction(g)), verified_optimum=g,
                verification_scope="All nonnegative real orders and all fixed PIL targets",
                pil_target=pil["target"], pil_optimum_exact=pil["value"], pil_optimality_passed=True)


def _check_fields(expected, row):
    if row.get("instance_id") != expected["instance_id"]:
        raise ValueError("Expected the input case identifier")
    for key, value in row.items():
        if key not in expected or value != expected[key]:
            raise ValueError(f"Inconsistent long-run decision or evaluation: {key}")
