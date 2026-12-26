"""Select a certified representation of the submitted public plan.

The identity graph and the recovered graph have different statements. A full
recovery uses the reference's own inputs and objective, in both directions.
Only the trusted evaluator creates evidence. Submission JSON cannot supply it.
"""
import re

from . import semantic32, verdict32

BINDING = ("compiled_submission_sha256", "reference_sha256")
# The theorem proved for each route specifies these maps, not the participant.
REGIMES = {
    "public-plan-decoder": "identity",
    "indexed-input": "lossless-index-shift",
    "inactive-coordinates": "identity",
    "vehicle-permutation": "identity",
    "auxiliary-completion": "identity",
    "reversible-objective-sign": "identity",
}


def _hash(value):
    return isinstance(value, str) and bool(re.fullmatch(r"[0-9a-f]{64}", value))


def _bound(r, proof):
    active = r.get("lean_binding", {})
    fixed = r.get("effective_check", {}).get("fixed", {})
    if not all(_hash(active.get(k)) and proof.get(k) == active[k] for k in BINDING):
        return False
    for evidence in (fixed, r.get("strict_check", {})):
        if any(k in evidence and evidence[k] != active[k] for k in BINDING):
            return False
    # At top level reference_sha256 may identify the mathematical text.
    if "compiled_submission_sha256" in r and r["compiled_submission_sha256"] != active[BINDING[0]]:
        return False
    return True


def _audit_chain(proof):
    code = proof.get("module_sha256")
    logs = proof.get("log_sha256")
    return (isinstance(code, dict) and bool(code) and isinstance(logs, dict)
            and code.keys() == logs.keys() and all(_hash(x) for x in (*code.values(), *logs.values())))


def _encoded(r, proof):
    pid = r["problem"]
    if (r["interface"] != "default" or pid not in semantic32._ENCODINGS
            or proof.get("scope") != "lossless-decoder" or not verdict32._live(proof, r)
            or not _audit_chain(proof) or not _bound(r, proof)):
        return False
    if proof.get("recovery_claim") != semantic32._encoded_graph(pid).strip():
        return False
    required = {"R15.senses32", "R15.compared32", "R15.result", "R15.recovered35"}
    if pid in semantic32._IDENTITY:
        required.add("R15.observed32")
    return required <= set(proof["theorems"])


def _completion(r, proof):
    if (r["interface"] != "r20" or r.get("problem") != "P0174"
            or proof.get("scope") != "auxiliary-completion" or proof.get("input") != "identity"
            or proof.get("claim") != "PlanGraph.Equivalent (WholeReference.model p) (Recovery174.completed p)"
            or proof.get("route") != "interpreted-graph" or not _audit_chain(proof)
            or proof.get("criterion") != "PlanGraph.Equivalent"
            or proof.get("applies_to_submission") is not True or proof.get("audited") is not True
            or not proof.get("theorems")):
        return False
    from . import r20_evidence
    return (proof["module_sha256"].get("Recovery174.lean") == r20_evidence._RECOVERY
            and {"R20.graph", "R20Probe.checked", *r20_evidence._RECOVERY_TARGETS}
            <= set(proof["theorems"]))


def recovery(r):
    """Strict equality is handled first. Accept no narrower domain here."""
    if r.get("stage") != "lean" or r.get("variants") is not None:
        return None
    semantic = r.get("semantic_check", {})
    if semantic and _encoded(r, semantic):
        return ("semantic_check", semantic)
    fixed = r.get("effective_check", {}).get("fixed", {})
    proof = r.get("recovery_proof") or fixed.get("recovery_proof")
    if not proof or proof.get("status") != "equivalent" or not _bound(r, proof):
        return None
    if r["interface"] == "r20":
        valid = _completion(r, proof)
    else:
        scope = proof.get("scope")
        if (r["interface"] != "default" or scope not in REGIMES
                or proof.get("input") != REGIMES[scope]
                or proof.get("criterion") != "decoded-plan-and-value"
                or not _hash(proof.get("gate_sha256")) or not _hash(proof.get("audit_sha256"))):
            return None
        names = set(proof.get("theorems", ()))
        if scope == "reversible-objective-sign":
            from whole import effective_search
            valid = (r["problem"] == "P0448"
                     and proof.get("source_sha256") == effective_search.SIGNED_PIN
                     and set(effective_search.SIGNED_TARGETS) <= names)
        elif scope == "auxiliary-completion":
            from whole import reviewed_proofs
            label, pin = reviewed_proofs.COMPLETIONS.get(r["problem"], ("", None))
            valid = (bool(label) and pin == proof["gate_sha256"]
                     and {label + ".total", label + ".recover"} <= names)
        else:
            from . import recovery35
            route = recovery35.strategy(r["problem"], fixed.get("scope"))
            valid = (route and route[1:] == (scope, proof["input"])
                     and r.get("proof_route") == "decision-transfer"
                     and "ortopiaRecovery" in names
                     and proof.get("source_sha256") == recovery35.PINS[route[0]]
                     and all(proof[k] == fixed.get(k) for k in ("gate_sha256", "audit_sha256")))
    if not valid:
        return None
    location = ("recovery_proof" if r.get("recovery_proof")
                else "effective_check.fixed.recovery_proof")
    return location, proof


def scoped_match(r):
    """Expose specialized proofs without granting unrestricted graph equality."""
    if r.get("stage") != "lean":
        return None
    check = r.get("real_specialization", {})
    if (check and check == r.get("effective_check", {}).get("fixed")
            and check.get("status") == "equivalent-real"
            and check.get("criterion") == "PlanGraph.Equivalent"
            and check.get("candidate_proof_sha256") == r.get("judge_sha256")
            and all(_hash(check.get(k)) for k in ("source_sha256", "candidate_proof_sha256", "log_sha256"))
            and {"sum_standard", "ordered", "effective"} <= set(check.get("theorems", ()))):
        return {"scope": "real-arithmetic", "evidence": "real_specialization"}
    check = r.get("semantic_check", {})
    if (check.get("scope") in ("domain-restricted", "standard-interpretation")
            and verdict32._live(check, r) and _audit_chain(check)):
        return {"scope": check["scope"], "evidence": "semantic_check",
                "condition": check.get("interpretation")}
    return None
