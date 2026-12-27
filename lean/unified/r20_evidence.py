"""Kernel-checked R20 witnesses on the live JSON, with no archived submissions."""

from __future__ import annotations

import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import proof_limits
from whole import basis
from . import late_adapter as late, library, r20semantic39

# This registry selects which mathematical conjecture to try. No outcome is
# reported unless the target has been proved against the active two models.
_ROUTES = {
    "P0174": ("r20", "operational"),
    "P0190": ("r20", "separated-feasibility"),
    "P0452": ("r20", "separated-feasibility"),
    "P0462": ("r21", "separated-cost"),
    "P0474": ("r23", "equivalent"),
    "P0478": (None, "separated-feasibility"),
    "P0480": (None, "separated-feasibility"),
    "P0483": ("r21", "separated-cost"),
    "P0491": ("r23", "equivalent"),
    "P0493": ("r21", "separated-cost"),
    "P0494": ("r21", "separated-feasibility"),
    "P0495": (None, "equivalent"),
    "P0497": (None, "equivalent"),
    "P0516": (None, "separated-feasibility"),
    "P0522": (None, "separated-cost"),
}
_DIGESTS = {
    "P0174": "923d1c3ff19e1fecbd84c1c866e6115514705ec8e981b51c7420be70d7306eb3",
    "P0190": "f3303fb76246d702fab946441511b0407588b16e47afa1b3c179267a2d2202b6",
    "P0452": "9f84ebca47c9d8c2be83641550d0091f77b8d10e25e871d48ca022c40d65e48e",
    "P0462": "b565253c4dc204b9d7551dc3b40a9a06dc7d3a9e4babc4832a3b2bb72016994e",
    "P0474": "abf804abe47aecd6026a0836fff5728ab2a67be6a14d5a3873c70607e82321e3",
    "P0478": "75d6362c70fecef44f66fc2064e9aca4ed86716ce6da819b81dcadc07a896b36",
    "P0480": "f38ec8c7def6f3aa31d69b5aebe9ef5cd22c03c353589977e3a1c466d2e42a98",
    "P0483": "3592ab3b5fd4b3031db07f9bd3941ab235a4b497f9a6b6306c961b5b6954acd2",
    "P0491": "0ddfcf14d543e46645fe422b542b9bc3bd5e20ad93f43a4f164cf26e935c4ab9",
    "P0493": "9d218c372d5d1979ad991c255340c8fdc2a19062d8a8275eeb562bf5f5757f70",
    "P0494": "b911450bf0f913c75a333372da02b87454b4ef9803cb7afbd0d14a0f9d6d0804",
    "P0495": "9ab6b0f461236bb309c272e413b862b9b80538790e8ca5ab9f6ac9e17d2fe503",
    "P0497": "9c1fd04e3b5fa81b91a25655dc723540113b968e7836798f0dc4ad8e6448374c",
    "P0516": "ffb218039aeb5ba7f62409d6d38610e662ac739a317d785a9ab8dc3c7546c4b4",
    "P0522": "ef7826907916199b5f43c5ecf8cf9f1376eacd167256e58ced1c1bcd91885bc9",
}
_CRITERIA = {
    "operational": ("operational-decision-transfer", "current-operational-transfer"),
    "equivalent": ("PlanGraph.Equivalent", "current-reference-and-submission"),
    "separated-cost": ("objective-separation", "current-cost-separation"),
    "separated-feasibility": ("feasible-existence", "current-feasibility-separation"),
}


def _proofs(pid, label):
    if label:
        folder = late._BASE / "late" / label / pid
        digest = library._index()[f"late/{label}/{pid}/plan.json"]
        plan = json.loads(late._read(folder / "plan.json", digest))
        if (plan["problem"], plan["round"], plan["inputs"]) != (pid, label, ["Submission.lean"]):
            raise ValueError("Invalid R20 witness plan")
        for name in plan["modules"]:
            if name in ("CheckSubmission.lean", "Search.lean"):
                yield name, late._read(folder / name, plan["hashes"][name]), plan["targets"][name]
    # Prefer a full operating day over a difference in how early failure is reported.
    probe = "separation478.lean" if pid == "P0478" else pid + ".lean"
    proof = late._BASE / "r20_probes" / probe
    yield "Current.lean", late._read(proof, _DIGESTS[pid]), ["R20Probe.checked"]


def _options(src):
    imports = list(re.finditer(rb"(?m)^import [^\n]+\n", src))
    if imports:
        i = imports[-1].end()
        src = (src[:i] + b"set_option linter.unnecessarySeqFocus false\n"
               b"set_option linter.unreachableTactic false\n" + src[i:])
    return src


def _check(pid, label, compiler, work):
    with tempfile.TemporaryDirectory(prefix="ortopia-r20-witness-") as tmp:
        out = Path(tmp)
        for obj in work.glob("*.olean"):
            if obj.stem not in ("Search", "CheckSubmission", "Current"):
                shutil.copyfile(obj, out / obj.name)
        hashes, logs, proofs = {}, {}, []
        for name, src, targets in _proofs(pid, label):
            proof_limits.mark_phase("r20-witness-" + name[:-5])
            src = _options(src)
            if name == "Current.lean":
                src, targets = r20semantic39.extend(pid, src, targets)
            (out / name).write_bytes(src)
            log = basis.rows.run_lean(
                compiler, out, ["-Dlinter.unusedVariables=false", "-o", name[:-5] + ".olean", name]
            )
            library.audit(log, targets)
            if pid == "P0174":
                basis.rows.audit(log, targets)
            hashes[name] = late._hash(src)
            logs[name] = late._hash(log.encode())
            proofs.extend(targets)
        if proof_limits.expired():
            raise subprocess.TimeoutExpired("lean", proof_limits.PROOF_SECONDS)
        fixed = dict(
            scope="r20-reference-only",
            theorem="R20Probe.checked",
            theorems=proofs,
            module_sha256=hashes,
            audit_sha256=logs,
            compiled_submission_sha256=late._hash((work / "Submission.lean").read_bytes()),
            reference_sha256=late._hash((work / "WholeReference.lean").read_bytes()),
        )
        r20semantic39.attach(pid, fixed, src, log, targets, compiler, out)
        if pid == "P0190":
            from . import traffic36
            traffic36.verify(compiler, out, fixed)
        if pid == "P0174":
            # Current.olean imports the operational transfer for this exact
            # submission. Use it only while the fresh proof workspace exists.
            recovery = _recover174(compiler, out, fixed)
            if recovery:
                fixed["recovery_proof"] = recovery
        return fixed


_RECOVERY = "351c286c406e54aa6e3d4e7f2a4bd9fdc055d03146a479525c53ecc8748be301"
_RECOVERY_TARGETS = tuple("Recovery174." + name for name in (
    "observation", "unchanged", "roundTrip", "restoreFeasible", "graph"
))


def _recover174(compiler, out, fixed):
    """Prove full coverage with auxiliary completions, preserving every live output."""
    phase = proof_limits.current_phase()
    try:
        remaining = proof_limits.timeout_seconds()
        if remaining < 10:
            return None
        with proof_limits.attempt_window(min(120, remaining - 5)):
            proof_limits.mark_phase("r20-auxiliary-completion")
            src = late._read(late._BASE / "r20_probes/recovery174.lean", _RECOVERY)
            log = basis.rows.run_lean(compiler, out, ["--stdin"], src.decode())
            library.audit(log, _RECOVERY_TARGETS)
            basis.rows.audit(log, _RECOVERY_TARGETS)
            if proof_limits.expired():
                return None
            return dict(
                status="equivalent", scope="auxiliary-completion", route="interpreted-graph",
                criterion="PlanGraph.Equivalent", audited=True, applies_to_submission=True,
                certifies_manuscript=False, theorem=_RECOVERY_TARGETS[-1], input="identity",
                theorems=[*fixed["theorems"], *_RECOVERY_TARGETS],
                module_sha256={**fixed["module_sha256"], "Recovery174.lean": _RECOVERY},
                log_sha256={**fixed["audit_sha256"], "Recovery174.lean": late._hash(log.encode())},
                compiled_submission_sha256=fixed["compiled_submission_sha256"],
                reference_sha256=fixed["reference_sha256"],
                claim="PlanGraph.Equivalent (WholeReference.model p) (Recovery174.completed p)",
                auxiliary_fields=[
                    "robotArrival at origin", "pickerArrival at origin",
                    "robotPath terminal rank", "pickerPath terminal rank", "queue terminal rank",
                ],
                interpretation=(
                    "Each submitted output is preserved. Vary only nonnegative origin clocks "
                    "and terminal ranks satisfying the original incoming order inequalities. "
                    "These completions cover every reference plan at its exact objective value."
                ),
                limitation="One submitted output may have several valid auxiliary completions.",
            )
    except (ValueError, OSError, RuntimeError, KeyError, subprocess.TimeoutExpired):
        return None
    finally:
        proof_limits.mark_phase(phase)


_ORIGIN = "6fc9cfc0a7702274586b703093f125dc18eb230429ceabe4b45bb6e8505341f2"
_ORIGIN_TARGETS = ("Origin174.standard", "Origin174.notSubmitted", "Origin174.different")


def _origin_refutation(work, compiler):
    """The public graph retains the artificial origin clock even after a decoder succeeds."""
    if not work or proof_limits.expired():
        return None
    phase = proof_limits.current_phase()
    try:
        with proof_limits.attempt_window(150):
            proof_limits.mark_phase("r20-origin-clock")
            source = late._read(late._BASE / "r20_probes/origin174.lean", _ORIGIN)
            log = basis.rows.run_lean(compiler, work, ["--stdin"], source.decode())
            library.audit(log, _ORIGIN_TARGETS)
            basis.rows.audit(log, _ORIGIN_TARGETS)
            if proof_limits.expired():
                return None
            return dict(
                scope="r20-reference-only", criterion="PlanGraph.Equivalent", status="different",
                theorem=_ORIGIN_TARGETS[-1], theorems=list(_ORIGIN_TARGETS),
                source_sha256=late._hash(source), log_sha256=late._hash(log.encode()),
                compiled_submission_sha256=late._hash((work / "Submission.lean").read_bytes()),
                reference_sha256=late._hash((work / "WholeReference.lean").read_bytes()),
                boundary="The public reference allows a nonzero arrival at the artificial origin.",
            )
    except (ValueError, OSError, RuntimeError, subprocess.TimeoutExpired):
        return None
    finally:
        proof_limits.mark_phase(phase)


def verify(pid, work, compiler, receipt):
    if pid not in _ROUTES:
        return False
    label, status = _ROUTES[pid]
    try:
        with proof_limits.attempt_window(300):
            fixed = _check(pid, label, compiler, work)
    except (ValueError, OSError, RuntimeError, KeyError, subprocess.TimeoutExpired) as exc:
        # Failed proofs never refute a submission. Keep other routes available.
        receipt["r20_witness_attempt"] = type(exc).__name__
        fixed = None
    strict = _origin_refutation(work, compiler) if pid == "P0174" else None
    if strict:
        receipt["strict_check"] = strict
    if fixed is None:
        if strict:
            receipt.update(
                stage="lean", proof_route="r20-current-witness", whole="different",
                business_status="counterexample-needs-review",
                effective_check={"fixed": strict}, certificate="refutation-of-whole-equivalence",
            )
            return True
        return False
    criterion, certificate = _CRITERIA[status]
    if pid == "P0480":
        fixed["boundary"] = "A covering envelope may be wider than the projected reachable set."
    if pid == "P0522":
        fixed["boundary"] = (
            "R20 accepts abstract operators and a deterministic two-jump count. "
            "This is not a counterexample under a unit-rate Poisson law."
        )
    if pid == "P0516":
        fixed["boundary"] = "An off-support shock has probability zero in the R20 input law."
    whole = "equivalent" if status == "equivalent" else "different"
    if status == "operational":
        # Projecting out dummy-node fields does not prove raw graph equality.
        whole, status = ("different" if strict else "unknown"), "equivalent"
        fixed["auxiliary_fields"] = ["artificial end-node order", "artificial origin arrival"]
        if "recovery_proof" in fixed:
            receipt["recovery_proof"] = fixed.pop("recovery_proof")
    fixed.update(status=status, criterion=criterion)
    receipt.update(
        stage="lean", proof_route="r20-current-witness",
        whole=whole,
        business_status=status, effective_check={"fixed": fixed}, certificate=certificate,
    )
    return True


# This list proof uses the original index/point interface. R20 uses records,
# heterogeneous locker radii and task splits, and is checked separately above.
_RELOAD = "73fee880ea81cc41ca15b667bf378314efd7732f2a07e247e81316530f6b4c29"
_INDEXED = "35022c633a4f8804b61f6828320f0fd236bd5e8fc4ff04b0d5bada8291fda73c"


def _default_source():
    base = late._read(late._BASE / "routes" / (_RELOAD + ".lean"), _RELOAD)
    lemma = late._read(late._BASE / "r20_probes/default494.lean", _INDEXED)
    return (base + b"\n" + lemma).decode("utf8")


def check_default(pid, work, compiler, interface):
    if (pid != "P0494" or not interface or interface[0] != "WholeReference"
            or interface[-1] != {"fixed": "WholeReference.model p"} or proof_limits.expired()):
        return None
    phase = proof_limits.current_phase()
    try:
        with proof_limits.attempt_window(300):
            proof_limits.mark_phase("indexed-route-equivalence")
            if not isinstance(compiler, basis.rows.LeanWithImports):
                compiler = basis.with_mathlib(compiler)
            source = _default_source()
            out = basis.rows.run_lean(compiler, work, ["--stdin"], source)
            library.audit(out, ["Reload.itineraryEq", "Live494.checked"])
            if proof_limits.expired():
                return None
            fixed = dict(
                criterion="PlanGraph.Equivalent", scope="reference-only", status="equivalent",
                theorem="Live494.checked", theorems=["Reload.itineraryEq", "Live494.checked"],
                source_sha256=late._hash(source.encode()),
                audit_sha256=late._hash(out.encode()),
                compiled_submission_sha256=late._hash((work / "Submission.lean").read_bytes()),
                reference_sha256=late._hash((work / "WholeReference.lean").read_bytes()),
            )
    except (OSError, RuntimeError, ValueError, subprocess.TimeoutExpired):
        return None
    finally:
        proof_limits.mark_phase(phase)
    return dict(
        problem=pid, stage="lean", whole="equivalent", business_status="equivalent",
        proof_route="indexed-routes", scope="reference-only", criterion="lean-plan-1",
        certificate="current-reference-and-submission", effective_check={"fixed": fixed},
        strict_result="correct",
    )


check_ready = check_default


_EXPOSURE = "c6dafad268f06ef73c6f76fc8ff85bc588210facff9c1a7327e0437424cffd94"
_EXPOSURE_TARGETS = ["Live491.policyForward", "Live491.unique", "Live491.homogeneous", "Live491.denominators", "Live491.pathMeasurable", "Live491.realIntegral", "Live491.pathStrict"]


def diagnostics_default(pid, work, compiler):
    """Facts about a live arrival model. Continue all whole-model searches."""
    if pid != "P0491" or proof_limits.expired():
        return []
    phase = proof_limits.current_phase()
    try:
        with proof_limits.attempt_window(160):
            proof_limits.mark_phase("arrival-exposure-lemmas")
            if not isinstance(compiler, basis.rows.LeanWithImports):
                compiler = basis.with_mathlib(compiler)
            src = late._read(late._BASE / "r20_probes/default491.lean", _EXPOSURE)
            out = basis.rows.run_lean(compiler, work, ["--stdin"], src.decode("utf8"))
            library.audit(out, _EXPOSURE_TARGETS)
            if proof_limits.expired():
                return []
            return [dict(
                route="arrival-exposure", status="theorems-only", scope="reference-only",
                theorems=_EXPOSURE_TARGETS.copy(),
                source_sha256=late._hash(src), audit_sha256=late._hash(out.encode()),
                compiled_submission_sha256=late._hash((work / "Submission.lean").read_bytes()),
                reference_sha256=late._hash((work / "WholeReference.lean").read_bytes()),
                detail="Forward policy feasibility. Reverse recovery and objective equality remain open.",
            )]
    except (OSError, RuntimeError, ValueError, subprocess.TimeoutExpired):
        return []
    finally:
        proof_limits.mark_phase(phase)
