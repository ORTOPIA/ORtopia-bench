"""Frozen public-graph diagnostic and source-level business assessment.

Only the evaluator calls attach with its freshly computed result. There is no
path for importing a label, a proof log or a receipt as a submission.
"""
from hashlib import sha256

from . import interface35


def _outcome(r, pid, raw):
    stage = r.get("stage")
    if stage == "valid-syntax":
        return "not-run", "syntax-only"
    if stage == "invalid-submission":
        return "invalid", stage
    if stage in ("mapping-unresolved", "proof-unavailable", "unsupported", "referee-timeout"):
        return "undetermined", stage
    if stage != "lean":
        return "error", stage or "missing-stage"
    if r.get("problem") != pid or r.get("submission_sha256") != sha256(raw).hexdigest():
        return "error", "submission-binding"
    interface = r["interface"]
    criterion = {"default": "lean-plan-1", "r20": "r20-plan-graph"}.get(interface)
    if not criterion or r.get("criterion") != criterion:
        return "error", "unrecognized-criterion"
    result = r.get("whole")
    variants = r.get("variants")
    if variants is not None:
        if not isinstance(variants, dict) or not variants:
            return "error", "invalid-rule-evidence"
        if (result in ("equivalent", "different") and
                not all(x == result for x in variants.values())):
            return "undetermined", "rule-disagreement"
    if result in ("unknown", "convention-dependent"):
        return "undetermined", ("rule-disagreement" if result == "convention-dependent"
                                else "no-complete-graph-proof")
    # The joint graph covers all feasible decisions, not only optimal ones.
    if result == "equivalent" and r.get("strict_result") == "correct":
        return "pass", "equivalence-proved"
    if result == "different" and r.get("strict_result") == "not-passed":
        return "fail", "equivalence-refuted"
    return "error", "inconsistent-graph-evidence"


EDITION = "all-feasible-pairs-1"


def _diagnose(r, pid, raw):
    """Retain the prior interpretation and proof details for audit only."""
    verdict, reason = _outcome(r, pid, raw)
    raw_verdict = verdict
    recovered = None
    if verdict in ("fail", "undetermined") and reason in ("equivalence-refuted", "no-complete-graph-proof"):
        recovered = interface35.recovery(r)
        if recovered:
            verdict, reason = "pass", "full-recovery-proved"
    reformulation = None
    if reason in ("equivalence-refuted", "no-complete-graph-proof"):
        from . import reform38
        reformulation = reform38.classify(r)
        if reformulation:
            verdict, reason = "pass", "valid-reformulation-proved"
    interpretation = None
    if not recovered and reason in ("equivalence-refuted", "no-complete-graph-proof"):
        from . import model36
        interpretation = model36.evidence(r)
        if interpretation and interpretation.get("certified") is True:
            verdict, reason = "pass", "reference-mathematics-proved"
        elif interpretation and interpretation.get("refuted") is True:
            verdict, reason = "fail", "same-input-counterexample"
        elif interpretation:
            verdict, reason = "undetermined", "restricted-proof-only"
    semantic = None
    if reason in ("equivalence-refuted", "no-complete-graph-proof"):
        from . import semantic39
        semantic = semantic39.classify(r)
        if semantic:
            verdict, reason = semantic["verdict"], semantic["reason"]
        elif reason == "equivalence-refuted":
            verdict, reason = "undetermined", "public-graph-only"
    r["automatic_check"] = {
        "target": "public-plan-and-objective",
        "criterion": "recovered-plan-and-value" if recovered else "PlanGraph.Equivalent",
        "public_graph_verdict": raw_verdict,
        "interface": r["interface"],
        "verdict": verdict,
        "reason": reason,
        "certifies_manuscript": False,
    }
    if semantic:
        r["automatic_check"].update(semantic)
    if r.get("proof_route") == "physical-policy" and r.get("format") == "queue-policy-1":
        r["automatic_check"].update(target="reference-mathematics",
                                    criterion="finite-time-service-policy",
                                    policy_scope="any-common-routing-family")
    if reformulation:
        r["automatic_check"].update(
            target="reference-mathematics", criterion="optimization-reformulation",
            reformulation=reformulation,
        )
    if interpretation:
        r["automatic_check"].update(
            mathematical_check=interpretation,
            target="reference-mathematics",
            criterion=interpretation.get("criterion", "same-input-feasibility") if interpretation.get("refuted")
                      else "reference-plan-and-value",
        )
    if recovered:
        location, proof = recovered
        r["automatic_check"].update(recovery_scope=proof["scope"], evidence=location)
    elif raw_verdict in ("fail", "undetermined") and r.get("stage") == "lean":
        scoped = interface35.scoped_match(r)
        if scoped and verdict != "pass":
            r["automatic_check"]["scoped_match"] = scoped
            if (not interpretation and r.get("semantic_check", {}).get("extension_status") == "unproved"
                    and interface35._bound(r, r["semantic_check"]) and r.get("variants") is None
                    and reason in ("public-graph-only", "no-complete-graph-proof")):
                verdict = "undetermined"
                r["automatic_check"].update(verdict=verdict, reason="restricted-proof-only")
    if (r.get("counterexample41") or r.get("mathematical_rows")) and raw_verdict in ("pass", "fail", "undetermined"):
        from . import counter41
        case = counter41.classify(r, raw)
        if case:
            verdict = case["verdict"]
            r["automatic_check"].update(case)
            r["business_status"] = "reference-requirement-refuted"
        elif r.get("mathematical_rows") and verdict == "pass":
            # A graph proof alone cannot certify extra formulas.
            verdict = "undetermined"
            r["automatic_check"].update(verdict=verdict, reason="unchecked-mathematical-rows")
    # A difference in exposed coordinates may survive a proved recovery map.
    # Keep its scope visible even to a client that reads only this small object.
    if r.get("business_status"):
        r["automatic_check"]["business_status"] = r["business_status"]
        r["automatic_check"]["business_scope"] = r.get("scope", "reference-only")
    if raw_verdict == "fail" and verdict == "undetermined":
        r["automatic_check"]["refutes_public_graph_only"] = True
    for key in ("allocation_rule", "scored_components", "unscored_components"):
        if key in r:
            r["automatic_check"][key] = r[key]
    if r.get("example_based"):
        changes = r.get("scored_edited_fields", r.get("edited_fields"))
        r["automatic_check"]["unmodified_example"] = not changes
    return r


def attach(r, pid, raw):
    """Grade the frozen public observation. Diagnostics cannot promote an answer.

    PlanGraph.Strict.allFeasible_iff and refuted_iff justify using both kinds
    of joint graph evidence. The source of evidence is the internal evaluator,
    never the submission or a receipt supplied by a participant.
    """
    verdict, reason = _outcome(r, pid, raw)
    direct = verdict
    diagnostic = _diagnose(dict(r), pid, raw)["automatic_check"]
    # A certified contradiction on an additional mandatory row still disqualifies
    # a submission. Unchecked rows cannot be silently certified by a graph proof.
    refuted = diagnostic.get("reason") == "same-input-counterexample" and (
        diagnostic.get("verdict") == "fail")
    if refuted and reason in ("equivalence-proved", "equivalence-refuted",
                              "no-complete-graph-proof"):
        verdict, reason = "fail", "same-input-counterexample"
    elif verdict == "pass" and (r.get("mathematical_rows") or r.get("unscored_components")):
        verdict = "undetermined"
        reason = "unchecked-mathematical-rows" if r.get("mathematical_rows") else "unscored-components"

    check = dict(edition=EDITION, target="all-feasible-public-pairs",
                 criterion="PlanGraph.Strict.AllFeasible", public_graph_verdict=direct,
                 interface=r["interface"], verdict=verdict, reason=reason,
                 certifies_manuscript=False)
    for key in ("allocation_rule", "scored_components", "unscored_components",
                "unmodified_example", "policy_scope"):
        if key in diagnostic:
            check[key] = diagnostic[key]
    if reason == "same-input-counterexample":
        for key in ("criterion", "mathematical_check", "semantic_evidence"):
            if key in diagnostic:
                check[key] = diagnostic[key]
    if r.get("stage") == "lean":
        r["business_status"] = {"pass": "equivalent", "fail": "different"}.get(
            verdict, "unresolved")
        check["business_status"] = r["business_status"]
        check["business_scope"] = "all-feasible-public-pairs"
    # Keep supporting details isolated, without a second pass/fail label.
    r["supplemental_evidence"] = {k: v for k, v in diagnostic.items()
                                  if k not in ("verdict", "public_graph_verdict")}
    r["supplemental_evidence"]["scoring"] = False
    r["automatic_check"] = check
    # Publish both questions. An unconverted graph mismatch alone does not
    # refute the business contract. Never read a participant's verdict here.
    r.pop("business_check", None)
    r["primary_check"] = "automatic_check"
    if r.get("stage") == "lean" and direct in ("pass", "fail", "undetermined"):
        from . import business
        r["business_check"] = business.assess(r, direct, reason)
        r["primary_check"] = "business_check"
    from . import supplement
    supplement.describe(r)
    return r
