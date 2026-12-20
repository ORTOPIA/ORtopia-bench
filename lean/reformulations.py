"""Source binding, compilation and judgement checks for registered reformulations."""
import json
import shutil
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
SHARED = ("lean_equivalence/ModelJudge.lean", "whole/PlanGraph.lean", "OutcomeModels.lean")
FILES = ("Contract.lean", "Standard.lean", "ReformulationCheck.lean", "Judgement.lean")


def verify_file(path, expected, digest):
    content = path.read_bytes()
    if digest(content) != expected:
        raise ValueError(f"Reviewed source changed: {path.name}")
    return content


def load_registry(dirs, row_sources):
    registry = json.loads((HERE / "reformulations.json").read_text(encoding="utf-8"))
    if set(registry["shared"]) != set(SHARED):
        raise ValueError("The shared judgement modules are missing or unexpected")
    discovered = {pid for pid, folder in dirs.items()
                  if any((folder / "lean" / name).is_file()
                         for name in ("ReformulationCheck.lean", "Judgement.lean"))}
    if discovered != set(registry["problems"]):
        raise ValueError(f"Reformulation inventory mismatch: {sorted(discovered ^ set(registry['problems']))}")
    for pid, entry in registry["problems"].items():
        if pid not in dirs or entry["model_sha256"] != row_sources.get(pid):
            raise ValueError(f"{pid}: source model does not match the row registry")
        if set(entry["files"]) != set(FILES) or not entry["source_lines"]:
            raise ValueError(f"{pid}: incomplete reformulation record")
    return registry


def compile_shared(compiler, work, registry, digest, run_lean, audit, timeout):
    for relative in SHARED:
        source = HERE / relative
        verify_file(source, registry["shared"][relative], digest)
        shutil.copyfile(source, work / source.name)
        run_lean(compiler, work, ["-o", source.stem + ".olean", source.name], timeout=timeout)
    theorem = "OutcomeModels.swappedPlansDetected"
    audit(run_lean(compiler, work, ["--stdin"],
                   f"import OutcomeModels\n#print axioms {theorem}\n", timeout), [theorem])


def check(compiler, project, record, shared, digest, run_lean, audit, timeout, candidate=None):
    tex = verify_file(project / "mathematical_model.tex", record["model_sha256"], digest)
    if any(not (1 <= start <= end <= len(tex.splitlines())) for start, end in record["source_lines"]):
        raise ValueError("Invalid source line range for reformulation")
    with tempfile.TemporaryDirectory(prefix="lean-reformulation-") as tmp:
        work = Path(tmp)
        for relative in SHARED:
            filename = Path(relative).stem + ".olean"
            shutil.copyfile(shared / filename, work / filename)
        for filename in FILES:
            source = project / "lean" / filename
            verify_file(source, record["files"][filename], digest)
            if filename in ("ReformulationCheck.lean", "Judgement.lean"):
                shutil.copyfile(source, work / filename)
                run_lean(compiler, work, ["-o", Path(filename).stem + ".olean", filename], timeout=timeout)
        has_upper = "theorem certifiedUpper" in (work / "Judgement.lean").read_text(encoding="utf-8")
        if has_upper != record.get("check_upper", False):
            raise ValueError("Upper judgement and registered player directions disagree")
        suffixes = ["", "Upper"] if has_upper else [""]
        names = ["ReformulationCheck.equivalent"] + ["Judgement.certified" + s for s in suffixes]
        heads = ["Iff"] + ["PlanGraph.Equivalent"] * len(suffixes)
        targets = ", ".join(f"(``{name}, ``{head})" for name, head in zip(names, heads))
        query = f"""import Lean
import Judgement
open Lean Meta in
run_meta do
  for (decl, head) in [{targets}] do
    let info ← getConstInfo decl
    forallTelescope info.type fun _ conclusion => do
      unless conclusion.getAppFn.constName? == some head do
        throwError "unexpected conclusion of {{decl}}: {{conclusion}}"
"""
        if candidate is not None:
            candidate_bytes = candidate.read_bytes()
            for content, stem in [((HERE / "CheckCandidate.lean").read_bytes(), "CheckCandidate"),
                                  (candidate_bytes, "Candidate")]:
                (work / (stem + ".lean")).write_bytes(content)
                run_lean(compiler, work, ["-o", stem + ".olean", stem + ".lean"], timeout=timeout)
            query = "import CheckCandidate\nimport Candidate\n" + query
            for suffix in suffixes:
                model = "Candidate.model" + suffix
                proof = "Candidate.certified" + suffix
                query += f"  checkReformulation ``Judgement.certified{suffix} ``{model} ``{proof}\n"
                names.extend([model, proof])
        query += "\n".join("#print axioms " + name for name in names)
        audit(run_lean(compiler, work, ["--stdin"], query, timeout), names)
    result = {"status": "kernel-checked", "judgement": "PlanGraph.Equivalent",
              "source_lines": record["source_lines"],
              "proof": str(candidate) if candidate is not None else "lean/Judgement.lean"}
    if record.get("check_upper"):
        result["directions"] = ["max", "min"]
    if candidate is not None:
        result["candidate_sha256"] = digest(candidate_bytes)
    return result
