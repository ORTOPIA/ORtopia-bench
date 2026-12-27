"""Recheck transfer obstructions against the active submission and reference.

A strict minimization gap uses a feasible point and a strictly separated
uniform bound. A pathwise obstruction only refers to the declared pointwise
order. Differences in reported decisions alone do not settle recovery.
"""
from hashlib import sha256
from pathlib import Path
import re
import subprocess

import proof_limits
from whole import basis


_ROUTES = {
    "positive-time-policy-separation": (
        "Pricing", "observable", "mixtures",
        "A mixture of deterministic kernels adds no revenue threshold. "
        "A bridge from arbitrary admissible path laws is still required."),
    "nonmeasurable-public-control": (
        "Brownian", "observable", "replacement",
        "On this witness input a jointly measurable reference policy costs zero. "
        "It weakly improves every submitted control."),
    "attainable-reward": (
        "Queues", "observable", "physical",
        "On each admissible input all reward thresholds agree exactly when a feasible "
        "physical limit exists. A dominated LP flow is insufficient for separation."),
    "one-sided-existence": (
        "Existence", "feasibility", "incompatible",
        "A reference-admissible input has a feasible decision on exactly one side."),
    "strict-attainable-bound": (
        "Strict", "strict-bound", "incompatible",
        "A feasible cost lies strictly below a uniform lower bound for the other minimization problem."),
    "unattainable-pathwise-reward": (
        "Pathwise", "threshold", "incompatible",
        "A feasible reference reward has no pointwise dominating submitted policy on the same input. "
        "This concerns pathwise rewards, not expected values."),
    "initial-value": (
        "Initial", "recovery", "reported",
        "Every feasible submission admits a reference improvement preserving all earlier updates. "
        "Every optimal submission is a reference solution as observed, and conversely. "
        "All per-update values are recoverable from the observed policy and input."),
}

_PINS = {
    "Brownian": "7e2e6109f751d9b8a5dcab07d2c64fdb78ad634aa85ccb347bb9be7df6f4be52",
    "Pricing": "5268e0010594e234bf75f389155ffaa8912fc98d66498b711b1dd5f017ed309b",
    "Queues": "3b2ca668df4a45042402fc1f7ed9630d14863ee91f4003ff764f9fd0f698551e",
    "Existence": "6c06671243bfcdfe6482a2af99f247d9289947ff4f3a28a453f5245a0f7ef614",
    "Initial": "ef0b5094f93ae392b0df65f95a7058c66d0ba081ee826aa0e55d61ab9e5cbbf4",
    "Pathwise": "42eec563800b48cc443c2089bd6ceabc32810d6d49805fdf8afe881ac0e583eb",
    "Strict": "fc6030d308e70d24686068050b7b4b4f337b50110d073aea5934cfe5d05c27e2",
}


_PHYSICAL = {
    "nonmeasurable-public-control": (
        "P0467", "30b3983eb7d4a79f5af1d20f8ec6d74589f52fe3dfbf9986ddb96cda68ced39c",
        "Sections", "b5c85fc944f7312d5ef6c77d88104a2a52d7816df32f7e16c9fef4d6e7e72b75",
        ["TimeSections40.equivalent"],
        "At each time the control is a random variable. Dynamics and running costs "
        "use pathwise time integration and the outer expectation. Under this reading "
        "the submitted policy graph and long-run cost agree exactly. Joint measurability "
        "of time and outcome belongs only to the stricter original graph.",
    ),
    "positive-time-policy-separation": (
        "P0445", "7250b13232c60e511e09f3a36e3df0ceb2dd78af6f86a7da19aacd35528ab900",
        "Kernel", "a6e3065e0c60b32230bdf981458b87a780845fa5feeded67cd1ce8cd6ca39f5c",
        ["Pricing40.sectionLaw", "Pricing40.determined", "Pricing40.revenue",
         "Pricing40.exactPolicy", "Pricing40.integrableStep", "Pricing40.complete"],
        "Controlled Poisson sales, using the conditional next-sale law at each history. "
        "The survival equations determine all sale kernels and the full stock recursion. "
        "Freezing the private seed gives a history policy. Independent randomization adds "
        "no attainable revenue threshold. This does not identify arbitrary joint path encodings.",
    ),
}


def _gate(scope, base, *, physical=False):
    file, kind, theorem, detail = _ROUTES[scope]
    tail = (Path(__file__).with_suffix("") / (file + ".lean")).read_text(encoding="utf8")
    if sha256(tail.encode()).hexdigest() != _PINS[file]:
        raise ValueError("Changed transfer theorem")
    original = (["FirstSale31.checked", "FirstSale31.revenue", "FirstSale31.mismatch"]
                if scope == "positive-time-policy-separation" else ["ortopiaTransfer"])
    names = [*original, "Transfer39." + theorem]
    if scope == "initial-value":
        names.extend(["Transfer39.decoded", "Transfer39.valid"])
        base = "import Mathlib.Topology.Algebra.Order.Compact\n" + base
    if physical:
        pid, ref, module, pin, extra, detail = _PHYSICAL[scope]
        file = basis.rows.problem_dirs()[pid] / "mathematical_model.tex"
        if sha256(file.read_text(encoding="utf8").encode()).hexdigest() != ref:
            raise ValueError("Source mathematical definition changed")
        supplement = (Path(__file__).with_suffix("") / (module + ".lean")).read_text(encoding="utf8")
        if sha256(supplement.encode()).hexdigest() != pin:
            raise ValueError("Changed physical recovery theorem")
        tail += "\n" + supplement
        kind = "recovery"
        names.extend(extra)
    return base + "\n" + tail, kind, names, detail


def applicable(pid, scope):
    """Raw feasibility is insufficient for an interpreted or encoded input.

    Those routes must construct their own witness after decoding the real
    input domain. Their original graph probes remain available independently.
    """
    if scope not in _ROUTES:
        return False
    from . import native39, r20, semantic32
    return (pid not in r20.supported() and pid not in native39.SPECS
            and semantic32._SCOPE.get(pid) not in (
                "domain-restricted", "standard-interpretation", "lossless-decoder"))


def attempt(pid, scope, base, compiler, work, *, models=None):
    if not applicable(pid, scope):
        return None
    if proof_limits.expired():
        raise subprocess.TimeoutExpired("lean", proof_limits.PROOF_SECONDS)
    from . import semantic39
    if scope in _PHYSICAL and _PHYSICAL[scope][0] == pid:
        try:
            source, kind, names, detail = _gate(scope, base, physical=True)
            log = basis.rows.run_lean(compiler, work, ["--stdin"], source)
        except ValueError:
            pass  # A failed candidate-specific proof leaves the original diagnostic available.
        else:
            proof = semantic39.certify(pid, kind, source, log, names, models=models or work, detail=detail)
            if not proof:
                raise ValueError("Missing or invalid physical recovery audit")
            return source, log, proof
    source, kind, names, detail = _gate(scope, base)
    try:
        log = basis.rows.run_lean(compiler, work, ["--stdin"], source)
    except ValueError:
        # A stronger, model-specific supplement may not elaborate for a new
        # submission. Recompile its original graph gate independently. Pure
        # consequences of the original theorem need no duplicate attempt.
        if scope in ("one-sided-existence", "strict-attainable-bound", "unattainable-pathwise-reward"):
            raise
        return None
    proof = semantic39.certify(pid, kind, source, log, names, models=models or work, detail=detail)
    if not proof:
        raise ValueError("Missing or invalid decision-transfer audit")
    return source, log, proof


def verify(pid, proof, fixed):
    """Reconstruct the exact typed goal from an authorized proof-module prefix."""
    from . import gap31, templates
    if not isinstance(proof, dict) or not isinstance(fixed, dict):
        return False
    modules = fixed.get("modules")
    if not isinstance(modules, dict) or not modules or not applicable(pid, fixed.get("scope")):
        return False
    try:
        for route in templates.index().get(pid, ()):
            prefix = dict(list(route["modules"].items())[:len(modules)])
            if route["source"] == "Submission" and prefix == modules:
                break
        else:
            return False
        exports = set().union(*(gap31._printed_symbols(oid) for oid in prefix.values()))
        gate = gap31.gate_for(pid, list(prefix), exports)
        if not gate or gate[1] != fixed["scope"]:
            return False
        extra = _PHYSICAL.get(gate[1])
        physical = bool(extra and extra[0] == pid and proof.get("kind") == "recovery")
        source, kind, names, detail = _gate(gate[1], gate[2], physical=physical)
    except (OSError, ValueError, KeyError, RuntimeError):
        return False
    return (proof.get("problem") == pid and proof.get("audited") is True
            and proof.get("interface") == "default"
            and proof.get("detail") == detail and proof.get("kind") == kind
            and fixed.get("theorems") == [n for n in names if not n.startswith("Transfer39.") and (not physical or n not in extra[4])]
            and proof.get("theorems") == names
            and proof.get("source_sha256") == fixed.get("gate_sha256") == sha256(source.encode()).hexdigest()
            and all(re.fullmatch("[0-9a-f]{64}", str(proof.get(key)))
                    and proof.get(key) == fixed.get(key)
                    for key in ("audit_sha256", "compiled_submission_sha256", "reference_sha256")))
