"""Universal reformulation checks on the active reference and submission.

Each checked theorem quantifies over the whole reference domain. A proof
about an observation map alone, or a previously assigned business status,
cannot certify an optimization problem. Preserve the raw graph separately.
"""
from hashlib import sha256
from pathlib import Path
import re
import subprocess

import proof_limits
from whole import basis
from . import interface35


# These keys select proof obligations, never expected submission hashes.
_THRESHOLDS = ("threshold31", "graph31")
_TRANSFER = ("ortopiaTransfer",)
_EQUILIBRIUM = ("effective", "Equilibrium31.solutions", "Equilibrium31.bestResponses")
_ROUTES = {
    "P0177": (_THRESHOLDS, "dominated-route-removal", "identity",
              "Every route admits a no-worse shortcut. Optimal routes transfer both ways at equal cost."),
    "P0446": (_TRANSFER, "almost-sure-booking-actions", "identity",
              "Both feasible policies agree at every period almost surely under the given law. Revenue is preserved."),
    "P0458": (_TRANSFER, "planning-volume-and-execution", "identity",
              "Preserve volumes and objective values in both directions. Recover the executed actions, "
              "benchmark and proceeds. An undefined off-support rollout may be replaced at equal value."),
    "P0460": (_TRANSFER, "optimal-freight-policies", "reference-admissible-catalogue",
              "Discard only prohibited catalogue entries. Preserve all legal actions, reference policies "
              "and returns. Submitted solutions are optimal in every state."),
    "P0475": (_EQUILIBRIUM, "joint-equilibria-and-payoffs", "identity",
              "The feasibility objective selects precisely all joint best responses. "
              "Recover each manufacturer's profit from public decisions."),
    "P0489": (_THRESHOLDS, "almost-sure-inventory-controls", "identity",
              "Recover states and actions for all periods almost surely, with all attainable costs "
              "and optimal controllers preserved in both directions."),
}
_PINS = {
    "P0177": "1a9a0e2fdc13df07dd5592fea3cd46961815e39658e36bd261e494964435e64e",
    "P0446": "58278c85a5ed99c004bd52cc8383e6b254d119321d7370aa560233c8e9f7fdd8",
    "P0458": "c6a108e41d236d102857e83a59a31ce284f88f81dcbb76cec8167963cfe2b9ee",
    "P0460": "96408157bfcfecf781c9955853c1b359bb142788f59c88c3c61d5e0a974afa59",
    "P0475": "db85fefd6edda1993e97e580c727346a6c1169d8bc45478b6238dc2614100f2e",
    "P0489": "2984280e6bf2acd15dc70daa7bcf7c33a64c544ac3e18dace40b358e6f868bad"
}


def supported():
    return frozenset(_ROUTES)


def obligation(pid):
    return _ROUTES[pid][1]


def _digest(src):
    return sha256(src.encode("utf8")).hexdigest()


def gate(pid):
    src = (Path(__file__).with_suffix("") / (pid + ".lean")).read_text(encoding="utf8")
    if _digest(src) != _PINS[pid]:
        raise ValueError("Modified reformulation theorem")
    names = re.findall(r"(?m)^#print axioms (Reform38\.\w+)$", src)
    if "Reform38.valid" not in names or len(names) != len(set(names)):
        raise ValueError("Incomplete reformulation theorem audit")
    return src, names


def attempt(pid, base, required, compiler, root, *, models=None):
    """Try the stronger goal with all original obligations in the same Lean run."""
    if (pid not in _ROUTES or tuple(required) != _ROUTES[pid][0] or proof_limits.expired()):
        return None
    phase = proof_limits.current_phase()
    try:
        proof_limits.mark_phase("universal-reformulation")
        with proof_limits.attempt_window(300):
            tail, names = gate(pid)
            src = base + "\n" + tail
            out = basis.rows.run_lean(compiler, root, ["--stdin"], src)
            if proof_limits.expired() or "sorryAx" in out or "declaration uses 'sorry'" in out:
                return None
            basis.rows.audit(out, [*required, *names])
            work = models if models is not None else root
            _, scope, mapping, _ = _ROUTES[pid]
            proof = dict(
                criterion="optimization-reformulation", scope=scope, input=mapping,
                theorem="Reform38.valid", theorems=names, audited=True,
                source_sha256=_digest(tail), gate_sha256=_digest(src), audit_sha256=_digest(out),
                compiled_submission_sha256=sha256((work / "Submission.lean").read_bytes()).hexdigest(),
                reference_sha256=sha256((work / "WholeReference.lean").read_bytes()).hexdigest(),
            )
            return src, out, proof
    except (OSError, ValueError, KeyError, RuntimeError, subprocess.TimeoutExpired):
        return None
    finally:
        proof_limits.mark_phase(phase)


def classify(r):
    """Only called on internal results of this evaluation. Never load a user certificate."""
    pid = r.get("problem")
    if (pid not in _ROUTES or r.get("interface") != "default" or r.get("stage") != "lean"
            or r.get("variants") is not None or r.get("objective_obstruction")):
        return None
    fixed = r.get("effective_check", {}).get("fixed", {})
    proof = fixed.get("reformulation_proof")
    if not isinstance(proof, dict) or not interface35._bound(r, proof):
        return None
    required, scope, mapping, detail = _ROUTES[pid]
    try:
        _, names = gate(pid)
    except (OSError, ValueError, KeyError):
        return None
    if (proof.get("audited") is not True or proof.get("criterion") != "optimization-reformulation"
            or proof.get("scope") != scope or proof.get("input") != mapping
            or proof.get("theorem") != "Reform38.valid" or proof.get("theorems") != names
            or proof.get("source_sha256") != _PINS[pid]
            or any(not interface35._hash(proof.get(k)) or proof[k] != fixed.get(k)
                   for k in ("gate_sha256", "audit_sha256", *interface35.BINDING))):
        return None
    if required == _THRESHOLDS:
        strict = r.get("strict_check", {})
        if (r.get("proof_route") != "threshold-witness" or strict.get("theorems") != ["graph31"]
                or strict.get("audit_sha256") != proof["audit_sha256"]
                or fixed.get("theorems") != ["threshold31"]):
            return None
    elif fixed.get("theorems") != list(required):
        return None
    elif required == _TRANSFER:
        from . import templates
        if (r.get("proof_route") != "decision-transfer"
                or not any(t["source"] == "Submission" and t["modules"] == fixed.get("modules")
                           for t in templates.index().get(pid, ()))):
            return None
    elif fixed.get("proof") != pid + ".lean":
        return None
    return dict(scope=scope, input=mapping, theorem=proof["theorem"], detail=detail,
                evidence="effective_check.fixed.reformulation_proof")
