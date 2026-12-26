"""Keep the submitted graph, the interpreted graph and the source text distinct.

This module consumes only results produced inside the current evaluation. In
particular no prior grade, problem roster of mistakes, or caller-supplied
certificate is an input to the decision.
"""

from . import semantic32

_DIFFERENCES = frozenset((
    "different-objective-boundedness", "separated-feasibility",
    "separated-cost", "separated-observable", "separated-constraint",
    "different-at-fixed-coordinates", "counterexample-needs-review",
))


def _live(check, receipt):
    """Fail closed if there is no full audited theorem for the active models."""
    if not (check.get("status") == "equivalent"
            and check.get("scope") in ("lossless-decoder", "domain-restricted",
                                       "standard-interpretation", "alternative-reference")
            and check.get("route") == "interpreted-graph"
            and check.get("criterion") == "PlanGraph.Equivalent"
            and check.get("audited") is True and check.get("applies_to_submission") is True
            and check.get("theorems") and check.get("log_sha256")
            and check.get("module_sha256")):
        return False
    fixed = receipt.get("effective_check", {}).get("fixed", {})
    if receipt.get("compiled_submission_sha256") and receipt["compiled_submission_sha256"] != check.get("compiled_submission_sha256"):
        return False
    for name in ("reference_sha256", "compiled_submission_sha256"):
        if not check.get(name) or (fixed.get(name) and fixed[name] != check[name]):
            return False
    return True


def classify(receipt):
    """Record proof scope after the legacy graph and decoder searches finish."""
    if receipt.get("stage") != "lean" or "contract_status" in receipt:
        return receipt
    contract = receipt.get("business_status", "unknown")
    receipt["contract_status"] = contract
    receipt["manuscript_status"] = "not-certified"
    check = receipt.get("semantic_check", {})
    fixed = receipt.get("effective_check", {}).get("fixed", {})
    reasons = []
    if receipt.get("example_based") and not receipt.get("scored_edited_fields", receipt.get("edited_fields")):
        reasons.append("unmodified-public-example")
    if receipt.get("proof_route") == "reference-separation":
        reasons.append("abstract-reference-witness")
    if contract == "separated-observable":
        reasons.append("mandatory-observable-or-decoder-not-established")
    if contract == "separated-cost":
        reasons.append("attained-threshold-does-not-imply-strict-optimum-gap")
    if check.get("scope") == "alternative-reference":
        reasons.append("requires-reference-interpretation")
    if check and not _live(check, receipt):
        reasons.append("separate-or-partial-interpretation")
    status = contract
    if contract in _DIFFERENCES:
        if _live(check, receipt):
            if check.get("scope") == "alternative-reference":
                # Both the separation and an alternative equivalence can be true.
                status = "counterexample-needs-review"
            elif check.get("scope") == "lossless-decoder":
                status = "equivalent-with-decoder"
            else:
                status = "equivalent-under-interpretation"
            reasons.append("raw-difference-retained")
        elif (contract in ("separated-observable", "different-at-fixed-coordinates")
              or contract == "separated-cost" or check
              or receipt.get("problem") in semantic32.supported()
              or "abstract-reference-witness" in reasons
              or receipt.get("example_based")
              or fixed.get("boundary") or fixed.get("limitation")
              or (isinstance(fixed.get("witness"), dict) and fixed["witness"].get("limitation"))):
            status = "counterexample-needs-review"
            reasons.append("check-input-and-recovery-before-rejecting")
    elif contract in ("unresolved", "unknown", "requires-review") and _live(check, receipt):
        status = ("equivalent-with-decoder" if check.get("scope") == "lossless-decoder"
                  else "equivalent-under-interpretation")
    receipt["business_status"] = status
    receipt["review_reasons"] = reasons
    return receipt
