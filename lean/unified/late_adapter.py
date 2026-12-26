"""Replay applicable R20–R28 proof modules on the currently compiled JSON.

Only the input contract, submission, and reference from the current invocation
may define the models. Archived declarations for these modules are never loaded.
Local facts and adapted coordinate systems cannot yield a whole-model verdict.
"""

from __future__ import annotations

from hashlib import sha256
import json
import re
from pathlib import Path
import shutil
import subprocess
import tempfile

import proof_limits
from whole import basis

_BASE = Path(__file__).resolve().parent
_INDEX = "aa177e84bee4367413488832dc5509a8810a50cf36898ac416430e62ce79513e"
_PROOFS = {"CheckSubmission.lean", "InterfaceTest.lean", "Compare.lean", "Search.lean", "Rows.lean"}
_BRIDGE = """
namespace UnifiedLate
theorem checked (p : WholeReference.Parameter) :
    PlanGraph.Equivalent (WholeReference.model p) (_root_.submitted p) := by
"""
_STRICT = """  have h : ModelJudge.Equivalent (WholeReference.model p) (_root_.submitted p) :=
    Replay.checked p
  refine ⟨h.1, ?_⟩
  intro d hd x v
  constructor
  · intro ha
    exact ((h.2.2 d x v).mp ⟨hd, ha⟩).2
  · intro hb
    exact ((h.2.2 d x v).mpr ⟨(h.2.1 d).mp hd, hb⟩).2
"""
_AUDIT = """#print axioms checked
end UnifiedLate
"""


def _hash(data):
    return sha256(data).hexdigest()


def _read(file, digest):
    raw = file.read_bytes()
    if _hash(raw) == digest:
        return raw
    # Git may convert LF to CRLF or vice versa on checkout.
    lf = raw.replace(b"\r\n", b"\n")
    for content in (lf, lf.replace(b"\n", b"\r\n")):
        if _hash(content) == digest:
            return content
    raise ValueError("Altered proof asset: " + file.name)


def routes():
    return json.loads(_read(_BASE / "late_routes.json", _INDEX))


def supported():
    return frozenset(routes())


_CARE_SEPARATION = """
namespace UnifiedLate
open CareSeparation
theorem separated :
    (WholeReference.model par).accepts dX ∧
    (∃ y, (WholeReference.model par).feasible dX y) ∧
    ¬(∃ y, (_root_.submitted par).feasible dX y) :=
  CareSeparation.mismatchseparation
#print axioms separated
end UnifiedLate
"""


def _try(pid, label, digest, work, compiler, seen, *, current_r20=False):
    root = _BASE / "late" / label / pid
    plan = json.loads(_read(root / "plan.json", digest))
    if plan["problem"] != pid or plan["round"] != label or plan["inputs"] != ["Submission.lean"]:
        raise ValueError("Invalid live plan")
    # Even when the old interface differs, give the proof a chance against
    # the new one. Failure to elaborate is not a refutation of the model.
    files = {f: _read(root / f, plan["hashes"][f]) for f in plan["modules"] if f in _PROOFS}
    signature = tuple(_hash(b) for b in files.values())
    if not files or signature in seen:
        return None, {"round": label, "status": "duplicate-proof"}
    seen.add(signature)
    bridge = label == "r20" and plan["criterion"] in ("strict", "graph")
    separation = (current_r20 and label == "r20" and not bridge and
                  "CareSeparation.mismatchseparation" in plan["targets"].get("CheckSubmission.lean", []))
    if separation:
        files["Compare.lean"] += _CARE_SEPARATION.encode()
    if bridge:
        if "Compare.lean" not in files:
            raise ValueError("Missing comparison theorem")
        # Append the obligation directly to the trusted module. This forces
        # elaboration at the concrete types of both current models.
        body = _STRICT if plan["criterion"] == "strict" else "  exact Replay.checked p\n"
        files["Compare.lean"] += (_BRIDGE + body + _AUDIT).encode()
    with tempfile.TemporaryDirectory(prefix="ortopia-rebind-") as tmp:
        out = Path(tmp)
        for item in work.glob("*.olean"):
            if item.with_suffix(".lean").name not in _PROOFS:
                shutil.copyfile(item, out / item.name)
        proofs, logs, hashes = [], {}, {}
        for name, src in files.items():
            proof_limits.mark_phase("rebind-" + label + "-" + name[:-5])
            # Mathlib linter options are registered only after its imports.
            imports = list(re.finditer(rb"(?m)^import [^\n]+\n", src))
            if imports:
                i = imports[-1].end()
                src = (
                    src[:i] + b"set_option linter.unnecessarySeqFocus false\n"
                    b"set_option linter.unreachableTactic false\n" + src[i:]
                )
            (out / name).write_bytes(src)
            log = basis.rows.run_lean(
                compiler, out, ["-Dlinter.unusedVariables=false", "-o", name[:-5] + ".olean", name]
            )
            targets = list(plan["targets"].get(name, ()))
            if name == "Compare.lean" and separation:
                targets.append("UnifiedLate.separated")
            if name == "Compare.lean" and bridge:
                targets.append("UnifiedLate.checked")
            basis.rows.audit(log, targets)
            proofs.extend(targets)
            logs[name] = _hash(log.encode())
            hashes[name] = _hash(src)
        if not proofs or proof_limits.expired():
            return None, {"round": label, "status": "incomplete"}
    fixed = {
        "round": label,
        "scope": plan["criterion"],
        "theorems": proofs,
        "module_sha256": hashes,
        "audit_sha256": logs,
        "compiled_submission_sha256": _hash((work / "Submission.lean").read_bytes()),
        "reference_sha256": _hash((work / "WholeReference.lean").read_bytes()),
    }
    if separation:
        fixed.update(scope="r20-reference-only", status="separated-feasibility",
                     theorem="UnifiedLate.separated", criterion="feasible-existence")
        return dict(problem=pid, stage="lean", whole="different",
                    business_status="separated-feasibility", effective_check={"fixed": fixed},
                    certificate="current-feasibility-separation"), None
    if not bridge:
        fixed.update(status="theorems-only", note=plan["note"])
        return None, fixed
    fixed.update(
        status="equivalent", criterion="PlanGraph.Equivalent", theorem="UnifiedLate.checked"
    )
    return (
        dict(
            problem=pid,
            stage="lean",
            whole="equivalent",
            business_status="equivalent",
            effective_check={"fixed": fixed},
            certificate="current-reference-and-submission",
            criterion="lean-plan-1",
            proof_timeout_seconds=proof_limits.PROOF_SECONDS,
        ),
        None,
    )


def check_ready(pid, work, compiler):
    """Only for a fresh, successful general_kernel._one build in this process."""
    index = routes().get(pid)
    if not index:
        return None
    work = Path(work)
    if not all(
        (work / n).is_file()
        for n in (
            "Submission.olean",
            "WholeReference.olean",
            "InputContract.olean",
            "PlanGraph.olean",
            "Submission.lean",
            "WholeReference.lean",
        )
    ):
        return {"specialized": [{"status": "different-input-contract"}]}
    attempts, seen = [], set()
    # Try the latest lemma before the older special cases. Do not let these
    # supplemental checks consume the remaining general search budget.
    with proof_limits.attempt_window(300):
        # Prioritize the R20 whole-model bridge even if a newer module
        # establishes only a local lemma. Keep all usable evidence within budget.
        for label in sorted(index, key=lambda s: (s != "r20", -int(s[1:]))):
            if proof_limits.expired():
                break
            try:
                with proof_limits.attempt_window(90):
                    receipt, note = _try(pid, label, index[label], work, compiler, seen)
                if receipt:
                    return receipt
                attempts.append(note)
            except subprocess.TimeoutExpired:
                attempts.append({"round": label, "status": "timeout"})
            except (OSError, ValueError) as exc:
                # Never display a compiler dump of a contestant's model.
                attempts.append(
                    {"round": label, "status": "not-applicable", "reason": type(exc).__name__}
                )
    return {"specialized": attempts}
