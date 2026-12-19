"""Bound equation (8) on its original policy and uncertainty spaces and report a feasible policy."""

from pricing_support import independent, pricing_bounds
from pricing_support.conditional_policy import fixed_price_bound
from pricing_support.model import class_witness, reference_quote


def solve(instance, validate_only=False):
    if not isinstance(instance, dict):
        raise ValueError("Instance must be an object")
    # Accept the public generated form, a metadata-bearing instance, or just the original parameters.
    p = instance.get("parameters", instance)
    identifier = instance.get("instance_id", (instance.get("metadata") or {}).get("instance_id"))
    construction = instance.get("construction", {})
    if not isinstance(construction, dict):
        raise ValueError("construction must be an object when supplied")
    witness = class_witness(p, construction.get("hard_curve"))
    base = {"instance_id": identifier, "objective_sense":"minimize", "objective_value":None, "value":None,
            "scope":"Eq. (8), all admissible policies and the full Assumption 1 demand class.",
            "global_optimality_proved": False, "mip_gap":None, "variables":{}, "error":None}
    if witness is None:
        return dict(base, status="UNRESOLVED", reason="No regular demand curve was certified by the supported witness construction. Nonemptiness of the class remains unresolved.")
    if validate_only:
        return dict(base, status="VALIDATED", class_witness=witness)

    lower, proof = 0.0, "Nonnegative regret follows from the full-information deterministic upper benchmark."
    info = {"class_nonempty_witness": witness, "method":"universal_regret_interval",
            "lower_bound_proof":proof, "certified_upper_bound_policy":"constant_shutoff"}
    fixed = fixed_price_bound(p)
    info["conditional_low_price_policy"] = {
        "quote_function":"pricing_support.conditional_policy.lower_price_quote",
        "included_in_primary_interval":False, **fixed}
    # The specialized lower bound applies only when both programs independently
    # recognize and verify its hypotheses. Other valid inputs retain the universal bound.
    if all(key in instance for key in ("instance_id","scale","size","construction")):
        proposal = pricing_bounds.advance(instance, [])["result"]
        if proposal.get("status") == "verified":
            checked = independent.verify(instance, proposal, [])
            if checked["passed"]:
                lower = checked["lower_bound"]
                info.update(method="poisson_comparison", lower_bound_proof=checked["proof"],
                            hard_curve=checked["evidence"]["lower_bound_curve"],
                            hard_benchmark=checked["evidence"]["hard_benchmark"]["benchmark_revenue"],
                            modal_mass_enclosure=checked["evidence"]["modal_mass"]["interval"])
                alg = checked["evidence"]["paper_algorithm_1"]
                info["algorithm_1_comparison"] = {
                    "conditional_full_class_regret_upper":alg["uniform_regret_upper_transaction_convention"],
                    "conditional_hard_curve_regret_upper":alg["hard_curve_regret_upper_transaction_convention"],
                    "condition":alg["scope"], "simulation_replications":alg["replications"],
                    "quote_function":"pricing_support.pricing_bounds.algorithm1_quote",
                    "included_in_primary_interval":False}
            else:
                info["specialized_certificate_diagnostics"] = checked["issues"]
    reference = {"rule":"constant_shutoff", "action": reference_quote({"parameters":p},0),
                 "sale_count":0, "expected_revenue":0, "worst_case_regret":1,
                 "admissibility":"Constant history-independent price, zero demand, zero sales under every class member."}
    return dict(base, status="CERTIFIED_BOUNDS", claim="certified_bounds", lower_bound=lower, upper_bound=1.0,
                reference_policy=reference, variables={"pricing_policy":"constant_shutoff"}, certificate=info)
