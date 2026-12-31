"""Check Partition graph transfer and mutated controls."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_partition as strategy, solver_search


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {"observe": "(Prod.fst x)", "feasible": "Multiset.ofList List.foldr", "value": "List.foldr"}
_SUB = """
open WholeReference
abbrev GParam := Parameter
abbrev GInput := Input
abbrev GPlan := Plan
abbrev GValue := Value
def submitted (p : GParam) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p × List (Route p)
  accepts := validInput
  feasible := fun d x =>
    Multiset.ofList x.2 = x.1 ∧ x.2.length ≤ d.fleet ∧
    (∀ r ∈ x.2, r.length ≥ 1) ∧
    (∀ i : Fin p, x.2.foldr (fun r n =>
       n + r.foldr (fun j k => k + if j = i then 1 else 0) (0 : Nat)) (0 : Nat) = 1) ∧
    (∀ r ∈ x.2, r.foldr (fun i s => s + d.demand i) (0 : ℝ) ≤ d.capacity) ∧
    (∀ r ∈ x.2,
      let z := r.foldr (fun i (v : Vertex p × Prop) =>
        (some i,v.2 ∧ d.edge (some i) v.1 ≠ none)) (none, True)
      z.2 ∧ d.edge none z.1 ≠ none)
  observe := fun _ x => x.1
  value := fun d x => x.2.foldr (fun r s =>
    let z := r.foldr (fun i (v : ℝ × Vertex p) =>
        (v.1 + (d.edge (some i) v.2).elim 0 (fun a => a),some i)) (0,none)
    s + (z.1 + (d.edge none z.2).elim 0 (fun a => a))) 0
  sense := .min
"""


class PartitionTests(unittest.TestCase):
    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_transfer_and_controls(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/01a_freight_delivery"
                  / "Capacitated-Single-Depot-Vehicle-Routing_IJOC(UTD-24)_2024")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        self.assertTrue(strategy.applicable(ref, _HINT))
        self.assertFalse(strategy.applicable(ref, dict(_HINT, observe="other")))
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0122", LEAN, folder, core)
            for label, sub, expected in (
                    ("exact partition", _SUB, "equivalent"),
                    ("duplicate visits", _SUB.replace("(0 : Nat) = 1", "(0 : Nat) ≥ 1"), "unknown"),
                    ("altered cost", _SUB.replace("s + (z.1", "s + (2 * z.1"), "unknown")):
                with self.subTest(label=label), proof_limits.proof_window():
                    src = solver_search._header(header + sub, strategy.IMPORTS) + strategy.source(ref, _HINT)
                    self.assertEqual(kernel._proof_result(compiler, core, src), (expected, None, None))


if __name__ == "__main__":
    unittest.main()
