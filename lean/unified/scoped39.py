"""Semantic supplements to the public-graph separation tests.

Each supplement is checked in the same Lean module as the original test.
None of the original witnesses or observations is used as a verdict.
"""
from hashlib import sha256
from pathlib import Path
import re
import subprocess

import proof_limits
from whole import basis


_ROUTES = {
    "P0455": ("recovery", "Checking that both submitted event integrals exist is equivalent to the reference payment and profit integrability requirements. Policies transfer both ways with identical conditional profits and prices almost surely. The raw totalized integral can admit infinite bills and is excluded."),
    "P0465": ("observable", "On a two-period input, the submitted totalized integral reports zero profit on a nonintegrable order. Every reference policy averages at most -1. This is an encoding issue, not a valid finite-profit strategy."),
    "P0488": ("feasibility", "With demand 2, supply capacity 1 and a benchmark ceiling of 1/2, the reference learner exists. No submitted benchmark satisfies its two long-run inequalities."),
    "P0490": ("recovery", "Use the reference's empty initial state in the otherwise unused input slot. On every accepted reference instance both transfers preserve all orders on admissible states and the entire expected cost."),
    "P0498": ("observable", "Different post-exploration prices change the reported trace. This does not exclude recovery by a revenue-maximizing policy."),
    "P0505": ("observable", "On a one-event law with a null path, only the submission can attain the zero-cost threshold in the public interface. This law does not realize the six repeated renewal streams of the full queue model. No gap between infima is claimed."),
    "P0527": ("recovery", "On the mathematical model's stated domain, the steady-state expected travel time exists. Using actual finite limits, each reference plan satisfying this requirement is feasible in the unmodified submission and conversely, with the same service objective. No choice of a specific partition is required."),
    "P0528": ("recovery", "The reference requires every cost integral to be finite. On the real rectangle, checking definedness of every submitted charge and every inner demand integral gives exactly that domain and identical costs. This excludes the convention that an undefined integral counts as zero."),
    "P0529": ("strict-bound", "On a unit ring with constant periodic demand, an all-stop design costs 72.5, while the seven-copy restriction forces every submitted cost to be at least 100. The continuous reference permits spacing 4, exceeding the circumference. No claim is made for physically bounded spacing."),
}

_PINS = {
    "P0455": "75f0cb03ab41a317505ef9f75a5017e524d9afc0634a7bc337bcb17a0b3ff183",
    "P0465": "ee592949927bdc752c5544243147970443b4e731dab304ff7879c1d5d2382f38",
    "P0488": "531a768c778825e15115fb308afed03867fd637a40354d5fe476e2fee1dd138a",
    "P0490": "19900a9078c3824de82e0c37448032b8d7c73827589235f41d0508f1b1bce8ce",
    "P0498": "c963024c9165e5d294395c84132d900a277ba14c511fff3e2da2a08acde9be35",
    "P0505": "8a9a5b092b1dad5cf1403df8808c942b991866191ff72f0e580ad047a76c1b32",
    "P0527": "7cf1f2d2c9594d6c4a7fb36694ba4655052965d3a4ae5293223beb0783c7697d",
    "P0528": "e797a2bc2469e58fac09c45837cfda17b656d0037f9cf8128719cf9d2ed9a43f",
    "P0529": "fcccc6d77e0789ddbb3eac31b60c9b3cb2949a7bc7de317d2f9b9d87a7cfe422"
}


# P0455 uses the reference requirement of integrable payments and profits.
# P0527 assumes the existence of the steady-state expected travel time
# immediately after its definition. P0528 uses the reference requirement
# of finite cost integrals, verified on the two actual expression trees.
_MANUSCRIPTS = {
    "P0455": "09c462d8720cd851b29382c69152d5a481acc564fd266147bab1773d1cf80b86",
    "P0527": "797c8257c2d0aea659dc70ab1cca7456fb77f6c7a0b02016bdc3b73f96bbe3f2",
    "P0528": "1549b70bb9d9d81c6d4db05f06f8d764ea185e214d2a8ed6fd01c065905439d6",
}


def _manuscript(pid):
    path = basis.rows.problem_dirs()[pid] / "mathematical_model.tex"
    digest = sha256(path.read_text(encoding="utf8").encode()).hexdigest()
    if digest != _MANUSCRIPTS[pid]:
        raise ValueError("Reference mathematical definition changed")
    return digest


def _gate(pid):
    from . import scoped31
    kind, detail = _ROUTES[pid]
    base, names = scoped31._bridge(pid)
    tail = (Path(__file__).with_suffix("") / (pid + ".lean")).read_text(encoding="utf8")
    if sha256(tail.encode()).hexdigest() != _PINS[pid]:
        raise ValueError("Changed scope theorem")
    if pid == "P0465":
        base = "import Mathlib.Analysis.SpecialFunctions.NonIntegrable\n" + base
        names = (*names, "Scope39.reportedRegret")
    names = [*names, "Scope39.valid"]
    if pid in _MANUSCRIPTS:
        _manuscript(pid)
    if pid == "P0455":
        names.extend(["Payment39.bind", "Payment39.domain", "Payment39.complete"])
    if pid == "P0528":
        names.extend(["Charge39.demand", "Charge39.reference", "Charge39.domain", "Charge39.complete"])
    if pid == "P0527":
        names.extend(["Travel39.interpret", "Travel39.actual", "Travel39.preserve", "Travel39.complete"])
    if pid == "P0529":
        base = "import Mathlib.Analysis.SpecialFunctions.Integrals\n" + base
        names.append("Ring39.strict")
    return base + "\n" + tail, kind, names, detail


def source(pid):
    return _gate(pid)[0]


def attempt(pid, compiler, root, work):
    if pid not in _ROUTES or proof_limits.expired():
        return None
    from . import semantic39
    try:
        code, kind, names, detail = _gate(pid)
        with proof_limits.attempt_window(160):
            log = basis.rows.run_lean(compiler, root, ["--stdin"], code)
            proof = semantic39.certify(pid, kind, code, log, names, models=work, detail=detail)
        if proof and not proof_limits.expired():
            if pid in _MANUSCRIPTS:
                proof["mathematical_model_sha256"] = _manuscript(pid)
            return code, log, proof
    except (OSError, ValueError, KeyError, RuntimeError, subprocess.TimeoutExpired):
        # The original public-graph test remains available independently.
        pass
    return None


def verify(pid, proof, fixed):
    from . import scoped31
    if (not isinstance(proof, dict) or not isinstance(fixed, dict)
            or fixed.get("route") != "reference-separation"
            or fixed.get("scope") != "reference-only"):
        return False
    try:
        code, kind, names, detail = _gate(pid)
        if pid in _MANUSCRIPTS:
            digest = _manuscript(pid)
            if (proof.get("mathematical_model_sha256") != digest
                    or fixed.get("mathematical_model_sha256") != digest):
                return False
        chain = {key: sha256(src).hexdigest() for key, src in scoped31._chain(pid).items()}
    except (KeyError, IndexError, OSError, ValueError, RuntimeError):
        return False
    return (proof.get("audited") is True and proof.get("problem") == pid
            and proof.get("interface") == "default"
            and proof.get("kind") == kind and proof.get("detail") == detail
            and fixed.get("module_sha256") == chain
            and fixed.get("theorems") == names[:1] and proof.get("theorems") == names
            and proof.get("source_sha256") == fixed.get("source_sha256") == sha256(code.encode()).hexdigest()
            and all(re.fullmatch("[0-9a-f]{64}", str(proof.get(key)))
                    and proof.get(key) == fixed.get("log_sha256" if key == "audit_sha256" else key)
                    for key in ("audit_sha256", "compiled_submission_sha256", "reference_sha256")))
