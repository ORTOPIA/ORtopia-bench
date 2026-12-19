"""Bind a problem's whole-model proof obligations to its reviewed Lean reference."""
import json
from hashlib import sha256
from pathlib import Path
import shutil
import sys

EVALUATION = Path(__file__).resolve().parents[1] / "evaluation"
sys.path.insert(0, str(EVALUATION))
import grade


# The original pilots register their rows in grade; later pilots declare a profile.
# Use the registry so a missing file cannot silently downgrade a reviewed reference.
REFERENCE_IDS = frozenset(grade.ROWS).union(
    json.loads((EVALUATION / "meaning_pilot/profiles.json").read_bytes())
)


def has_reference(pid):
    return pid in REFERENCE_IDS


def reference_source(pid):
    """Lean declaration to follow the imports, outside any enclosing namespace."""
    if not has_reference(pid):
        raise ValueError(f"{pid} has no registered whole-model Lean reference")
    return (f"def Whole.{pid}.reference (p : Contract.Parameter) :\n"
            "    ModelJudge.Model (Contract.Data p) (Contract.Plan p) p.num.R :=\n"
            "  Contract.asModel p (Reference.model p)\n")


def prepare_reference(pid, lean, work, timeout=None):
    """Compile the pinned reference in the isolated problem build containing ModelJudge.olean."""
    if not has_reference(pid):
        raise ValueError(f"{pid} has no registered whole-model Lean reference")
    grade.reference_pins(pid)
    if pid == "P0411":
        lean = grade.LeanWithImports(lean, grade.p0411_mathlib_paths())
    folder = EVALUATION / pid
    for source in (EVALUATION / "Pilot.lean", folder / "Contract.lean", folder / "Reference.lean"):
        shutil.copyfile(source, work / source.name)
        grade.run_lean(lean, work, ["-o", source.stem + ".olean", source.name], timeout=timeout)
    return lean


def prepare_archive(pid, lean, work, timeout=None):
    """Replay the pinned source used by a problem-local adapter importing ArchiveReference."""
    archive = EVALUATION.parent / "lean_model_audit_20"
    pins = json.loads((archive / "sources.json").read_bytes())["problems"][pid]
    proof_pin = json.loads((archive / "verification.json").read_bytes())["problems"][pid]["proof_sha256"]
    paper = (archive / "references" / (pid + ".tex")).read_bytes()
    current = (grade.problem_dirs()[pid] / "mathematical_model.tex").read_bytes()
    proof = (archive / "proofs" / (pid + ".lean")).read_bytes()
    core = (archive / "AuditCore.lean").read_bytes()
    if (sha256(paper).hexdigest() != pins["reference_sha256"]
            or grade.source_digest(paper) != grade.source_digest(current)
            or sha256(proof).hexdigest() != proof_pin
            or grade.source_digest(core) != "53ba949ffa0ec81fdc4c34a98e0f005d2d88d638e828fbc8e7f3166b33a6191b"):
        raise ValueError(f"{pid}: archived Lean proof, dependency, or mathematical reference changed")
    for module, content in (("AuditCore", core), ("ArchiveReference", proof)):
        src = work / (module + ".lean")
        src.write_bytes(content)
        grade.run_lean(lean, work, ["-o", module + ".olean", src.name], timeout=timeout)
    return lean
