"""A revenue recursion also needs a comparison with competing offers."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_offer_value, solver_search, solver_witness


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {"observe": "(Prod.fst x)", "raw_type": "(GPlan p) × (List (Finset (Fin n)) × A)",
         "feasible": "List.toFinset List.get .chance .fare .arrival Fin.castSucc"}
_SUB = """
open BoundaryVariants
abbrev GParam := WholeReference.Parameter
abbrev GInput := WholeReference.Input
abbrev GPlan := WholeReference.Plan
abbrev GValue := WholeReference.Value
def submitted (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) ℝ where
  Raw := fun _ => Plan p × List (Offer p) × (Fin (p.periods+1) → Fin (p.seats+1) → ℝ)
  accepts := (WholeReference.model p).accepts
  feasible := fun d x =>
    let l := x.2.1
    let r := x.2.2
    (∀ s, s ∈ l.toFinset ↔ nondominated d s) ∧
    (l.Nodup ∧ ∅ ∈ l.toFinset ∧ l.length ≥ 1 ∧ l.length ≤ 2^p.products) ∧
    (∀ i j, i ≤ j → (∑ k in l.get i, d.chance (l.get i) k) ≤ ∑ k in l.get j, d.chance (l.get j) k) ∧
    (∀ t k, ∃ i, x.1 t k = l.get i) ∧
    (∀ t k, 0 ≤ r t k) ∧ (∀ k, r 0 k = 0) ∧ (∀ t, r t 0 = 0) ∧
    (∀ (t : Fin p.periods) (k : Fin p.seats), r t.succ k.succ = d.arrival * (∑ j in x.1 t k, d.fare j * d.chance (x.1 t k) j) +
      r t.castSucc k.succ ∧ True)
  observe := fun _ x => x.1
  value := fun _ x => x.2.2 (Fin.last p.periods) (Fin.last p.seats)
  sense := .max
"""


class OfferValueTests(unittest.TestCase):
    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_dominated_revenue(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/05_aviation_rail_maritime_ports"
                  / "Single-Leg-Airfare-Offer-Selection_MS(UTD-24)_2004")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        self.assertTrue(solver_offer_value.applicable(ref, _HINT))
        self.assertFalse(solver_offer_value.applicable(ref, dict(_HINT, observe="x")))
        self.assertFalse(solver_offer_value.applicable(ref, dict(_HINT, feasible="List.toFinset")))
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0447", LEAN, folder, core)
            opt = ("∀ s, nondominated d s → offerValue d (r t.castSucc k.succ) "
                   "(r t.castSucc k.castSucc) s ≤ r t.succ k.succ")
            for bound, want in (("True", ("different", (1, 1, 0), None)),
                                (opt, ("unknown", (1, 1, None), None))):
                with self.subTest(bound=bound), proof_limits.proof_window():
                    sub = _SUB.replace("∧ True)", "∧ " + bound + ")")
                    src = solver_search._header(header + sub, solver_witness.IMPORTS)
                    src += solver_offer_value.trial(ref, _HINT) + "end\n"
                    self.assertEqual(kernel._proof_result(compiler, core, src, 1), want)


if __name__ == "__main__":
    unittest.main()
