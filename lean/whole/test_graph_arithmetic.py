"""Exercise generated graph obligations, with real kernel and auditor."""
import os
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import whole_support
from whole import general_kernel as g, graph_arithmetic as a

LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
SETUP = """open scoped BigOperators
abbrev GParam := Nat
abbrev GInput (p : Nat) := Fin p → ℝ
abbrev GPlan (p : Nat) := Fin p → ℝ
abbrev GValue (_ : Nat) := ℝ
def reference (p : Nat) : ModelJudge.Model (GInput p) (GPlan p) ℝ where
  Raw := fun _ => GPlan p
  accepts := fun _ => True
  feasible := fun d x => ∀ i, 0 ≤ x i ∧ d i ≤ (x i)^2
  observe := fun _ x => x
  value := fun d x => ∑ i, (3 * x i + d i)
  sense := .min
def submitted (p : Nat) : ModelJudge.Model (GInput p) (GPlan p) ℝ where
  Raw := fun _ => GPlan p
  accepts := fun _ => False
  feasible := fun d x => ∀ i, Real.sqrt (d i) ≤ x i
  observe := fun _ x => x
  value := fun d x => 3 * (∑ i, x i) + ∑ i, d i
  sense := .min
"""


AUXILIARY = """
abbrev GParam := Nat
abbrev GInput (_ : Nat) := ℝ
abbrev GPlan (_ : Nat) := ℝ
abbrev GValue (_ : Nat) := ℝ
def reference (_ : Nat) : ModelJudge.Model ℝ ℝ ℝ where
  Raw := fun _ => ℝ
  accepts := fun _ => True
  feasible := fun d x => d ≤ x
  observe := fun _ x => x
  value := fun d x => x^2 + d
  sense := .min
def submitted (_ : Nat) : ModelJudge.Model ℝ ℝ ℝ where
  Raw := fun _ => ℝ × ℝ
  accepts := fun _ => True
  feasible := fun d x => d ≤ x.1 ∧ x.2 = x.1^2 + d
  observe := fun _ x => x.1
  value := fun _ x => x.2
  sense := .min
"""


@unittest.skipUnless(LEAN and os.getenv("RCO_MATHLIB_ROOT"), "requires Lean + mathlib 4.8")
class Arithmetic(unittest.TestCase):
    def test_kernel(self):
        with tempfile.TemporaryDirectory() as tmp:
            work = g._core(LEAN, Path(os.getenv("RCO_WHOLE_CORE_CACHE", tmp)))
            prefix = "".join("import " + s + "\n" for s in (*a.IMPORTS, "Pilot", "PlanGraph", "GraphTransfer"))
            prefix += ("set_option linter.unnecessarySeqFocus false\n"
                       "set_option linter.unreachableTactic false\n")
            proof = g._find("P0450", "reference p", ["reference"], mathlib=True)
            for src, correct in ((SETUP, True),
                                 (AUXILIARY, True),
                                 (AUXILIARY.replace("x.1^2 + d", "x.1^2 + d + 1"), False),
                                 (SETUP.replace("0 ≤ x i ∧ ", ""), False),
                                 (SETUP.replace("3 * (∑", "4 * (∑"), False)):
                with self.subTest(correct=correct, src=src[-165:]):
                    outcome, _, error = g._proof_result(g.basis.with_mathlib(LEAN), work,
                                                        prefix + g.OPTIONS + src + proof)
                    self.assertIsNone(error)
                    self.assertEqual(outcome == "equivalent", correct, outcome)

if __name__ == "__main__":
    unittest.main()
