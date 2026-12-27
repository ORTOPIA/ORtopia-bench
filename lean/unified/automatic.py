"""One public-model decision per live check, independent of manuscript scoring.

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
        if result in ("equivalent", "different") and set(variants.values()) != {result}:
            return "undetermined", "rule-disagreement"
    if result in ("unknown", "convention-dependent"):
        return "undetermined", ("rule-disagreement" if result == "convention-dependent"
                                else "no-complete-graph-proof")
    # A submission may be correct after a special decoder or with narrower
    # hypotheses. Preserve that conclusion separately in business_status.
    if result == "equivalent" and r.get("strict_result") == "correct":
        return "pass", "equivalence-proved"
    if result == "different" and r.get("strict_result") == "not-passed":
        return "fail", "equivalence-refuted"
    return "error", "inconsistent-graph-evidence"


def attach(r, pid, raw):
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
