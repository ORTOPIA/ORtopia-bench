"""Strength of a live theorem, separately from a difference of coordinates.

The entry points below consume only evaluator-owned evidence. Submission
documents cannot specify the kind of a theorem or pass in its audit.
"""
from hashlib import sha256
from pathlib import Path

import proof_limits
from whole import basis
from . import interface35

CRITERIA = {
    "recovery": "reference-recovery-and-value",
    "feasibility": "same-input-feasibility",
    "strict-bound": "strict-objective-separation",
    "attainment": "optimum-attainment",
    "unbounded": "objective-boundedness",
    "threshold": "attainable-threshold",
    "observable": "observable-difference-only",
}


def _digest(data):
    return sha256(data.encode() if isinstance(data, str) else data).hexdigest()


def certify(pid, kind, source, log, names, *, detail, models=None, binding=None, interface="default"):
    """Recheck the audit of an already successfully compiled, trusted gate."""
    if (kind not in CRITERIA or not names or not all(names) or len(set(names)) != len(names)
            or not detail or not source or not log or proof_limits.expired()):
        return None
    try:
        out = log.decode() if isinstance(log, bytes) else log
        if "declaration uses 'sorry'" in out or "sorryAx" in out:
            return None
        basis.rows.audit(out, names)
        if models is not None:
            current = {k: _digest((Path(models) / n).read_bytes())
                       for k, n in zip(interface35.BINDING, ("Submission.lean", "WholeReference.lean"))}
            if binding and any(binding.get(k) != current[k] for k in current):
                return None
        else:
            current = {k: binding[k] for k in interface35.BINDING}
        if not all(map(interface35._hash, current.values())):
            return None
    except (KeyError, OSError, TypeError, ValueError):
        return None
    return dict(current, problem=pid, interface=interface, kind=kind, audited=True, detail=detail,
                theorems=list(names), source_sha256=_digest(source), audit_sha256=_digest(log))


def classify(r):
    if r.get("stage") != "lean" or r.get("variants") is not None:
        return None
    fixed = r.get("effective_check", {}).get("fixed", {})
    if r.get("problem") == "P0431":
        fixed = r.get("objective_obstruction", {}).get("fixed", {})
    proof = fixed.get("semantic39")
    pid = r.get("problem")
    if (not isinstance(proof, dict) or proof.get("problem") != pid
            or proof.get("audited") is not True or proof.get("kind") not in CRITERIA
            or proof.get("interface") != r.get("interface")
            or not interface35._hash(proof.get("audit_sha256"))
            or not interface35._hash(proof.get("source_sha256"))
            or not interface35._bound(r, proof)):
        return None
    route = r.get("proof_route")
    if r.get("interface") == "r20":
        from . import r20semantic39 as checker
    elif route == "decision-transfer":
        from . import transfer39 as checker
    elif route == "reference-separation":
        from . import scoped39 as checker
    else:
        from . import native39 as checker
    if not checker.verify(pid, proof, fixed):
        return None
    kind = proof["kind"]
    if kind == "recovery":
        verdict, reason = "pass", "semantic-recovery-proved"
    elif kind == "observable":
        verdict, reason = "undetermined", "observable-only"
    else:
        verdict, reason = "fail", "same-input-counterexample"
    return dict(verdict=verdict, reason=reason, criterion=CRITERIA[kind],
                target="public-plan-and-objective" if kind == "observable" else "reference-mathematics",
                semantic_evidence={k: proof[k] for k in ("kind", "detail", "theorems", "source_sha256")})
