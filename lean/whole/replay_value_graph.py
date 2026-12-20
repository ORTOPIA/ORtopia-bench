"""Integration checks for each reference, with a private exact objective variable.

These check a standard auxiliary-variable transformation. They do not certify a
different submitted model or the translation from natural language to Lean.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import shutil
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from whole import basis

AUXILIARY = """
namespace ValueGraphAudit
open ModelJudge
set_option autoImplicit false
variable {I P V : Type}

def lifted (m : Model I P V) : Model I P V where
  Raw i := m.Raw i × V
  -- The submitted filter deliberately excludes every input.
  accepts := fun _ => False
  feasible i y := m.feasible i y.1 ∧ y.2 = m.value i y.1
  observe i y := m.observe i y.1
  value _ y := y.2
  sense := m.sense

theorem certify (m : Model I P V) : PlanGraph.Obligations m (lifted m) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i _ x hx
    exact ⟨(x, m.value i x), ⟨hx, rfl⟩, rfl, rfl⟩
  · intro i _ y hy
    exact ⟨y.1, hy.1, rfl, hy.2.symm⟩

end ValueGraphAudit
"""

def proof(pid):
    if pid == "P0462":
        return """
theorem checked (r : AllocationVariants.AllocationRule) :
    Whole.P0462.RequiredProof r
      (fun p => ValueGraphAudit.lifted (AllocationVariants.model r p)) :=
  fun p => ValueGraphAudit.certify (AllocationVariants.model r p)
"""
    return f"""
theorem checked : Whole.{pid}.RequiredProof
    (fun p => ValueGraphAudit.lifted (Whole.{pid}.reference p)) :=
  fun p => ValueGraphAudit.certify (Whole.{pid}.reference p)
"""

def check_one(pid, folder, lean, shared):
    state = basis.binding(pid, folder)
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        for path in shared.glob("*.olean"):
            shutil.copyfile(path, work / path.name)
        if state == "paper-reference":
            lean = basis.native_runner(pid, lean, folder, work)
        elif state == "pilot-reference":
            lean = basis.pilot.prepare_reference(pid, lean, work)
        elif pid == "P0462":
            basis.verify_allocation_conventions(folder)
            lean = basis.with_mathlib(lean)
            basis.compile_module(lean, work, folder / "lean/AllocationVariants.lean")
        else:
            raise ValueError(f"Missing reference for {pid}")
        basis.compile_module(lean, work, folder / "lean/WholeBasis.lean")
        query = "import WholeBasis\n" + AUXILIARY + proof(pid) + "\n#print axioms checked\n"
        result = basis.rows.run_lean(lean, work, ["--stdin"], query)
        basis.rows.audit(result, ["checked"])
        if pid == "P0476":
            reg = folder / "lean/P0476Regression.lean"
            shutil.copyfile(reg, work / reg.name)
            result = basis.rows.run_lean(lean, work, [reg.name])
            basis.rows.audit(result, ["P0476Regression." + k for k in
                                      ("exampleValid", "exampleFeasible", "excludedByOldRow")])
        return {"problem": pid, "value_graph": "kernel-checked",
                "rules": 2 if pid == "P0462" else 1,
                **({"speed_bound_counterexample": "kernel-checked"} if pid == "P0476" else {})}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--problem", nargs="+")
    parser.add_argument("--lean", default=os.getenv("LEAN_BIN") or shutil.which("lean"))
    args = parser.parse_args()
    folders = basis.rows.problem_dirs()
    ids = args.problem or sorted(folders)
    if not args.lean or args.jobs < 1 or set(ids) - folders.keys():
        parser.error("Set LEAN_BIN, use positive --jobs and registered problem IDs")
    with tempfile.TemporaryDirectory() as temp:
        shared = Path(temp)
        if "version 4.8.0," not in basis.rows.run_lean(args.lean, shared, ["--version"]):
            raise ValueError("Expected Lean 4.8.0")
        for src in ["lean_equivalence/ModelJudge.lean", "whole/PlanGraph.lean", "Reformulation.lean", "ConditionalReformulation.lean"]:
            basis.compile_module(args.lean, shared, basis.LEAN / src)
        def check(pid):
            try:
                return check_one(pid, folders[pid], args.lean, shared)
            except Exception as exc:
                return {"problem": pid, "error": str(exc)}
        with ThreadPoolExecutor(args.jobs) as pool:
            results = []
            for result in pool.map(check, ids):
                print(json.dumps(result), flush=True)
                results.append(result)
        if any("error" in r for r in results):
            raise SystemExit(1)

if __name__ == "__main__":
    main()
