"""Positive and negative controls for adaptive probes and finite sums."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

import proof_limits
from whole import general_kernel as kernel, solver_cardinality, solver_feedback, solver_search

LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")

REF = """
namespace WholeReference
abbrev Parameter := Unit
structure Input (p : Parameter) where
  allowed : Prop
  level : Nat
structure Plan (p : Parameter) where
  amount : Nat
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) Nat where
  Raw := fun _ => Plan p
  accepts := fun d => d.level = 0
  feasible := fun d _ => d.allowed
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
end WholeReference
abbrev GParam := WholeReference.Parameter
abbrev GInput := WholeReference.Input
abbrev GPlan := WholeReference.Plan
abbrev GValue (_ : GParam) := Nat
def submitted (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) Nat where
  Raw := fun _ => GPlan p
  accepts := fun _ => True
  feasible := fun _ _ => True
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
"""
ROWS = """
open scoped BigOperators
namespace WholeReference
def model (n : Nat) : ModelJudge.Model Bool (Fin n → Nat) Nat where
  Raw := fun _ => Fin n → Nat
  accepts := fun _ => True
  feasible := fun b x => (∀ i, x i = 0 ∨ x i = 1) ∧ (∑ i, x i) = if b = true then 1 else 0
  observe := fun _ x => x
  value := fun _ x => ∑ i, x i
  sense := .min
end WholeReference
def gold := WholeReference.model
def submitted (n : Nat) : ModelJudge.Model Bool (Fin n → Nat) Nat where
  Raw := fun _ => Fin n → Nat
  accepts := fun _ => True
  feasible := fun b x => (∀ i, x i ≤ 1) ∧ (b = true → (∑ i, x i) = 1) ∧ (∀ i, ¬ b = true → x i = 0)
  observe := fun _ x => x
  value := fun _ x => ∑ i, x i
  sense := .min
"""

PAIRS = [("()", "⟨True, 1⟩"), ("()", "⟨True, 0⟩")]
PREVIOUS = {"separation": {"completed": 2, "admitted_inputs": 1, "admitted_indices": [1]}}


class FeedbackTests(unittest.TestCase):
    def test_priority_does_not_insert_untrusted_text(self):
        with patch.object(solver_feedback.inputs, "candidates", return_value=PAIRS):
            entries = list(solver_feedback.proposals(REF, {"value": "#exit"}, PREVIOUS))
        self.assertEqual(entries[0][0], ("()", "⟨False, 0⟩"))
        self.assertNotIn("#exit", repr(entries))
        self.assertEqual(solver_feedback._record("⟨f (1,2), ⟨a,b⟩⟩"), ["f (1,2)", "⟨a,b⟩"])
        self.assertEqual(solver_search.separate(None, None, None, "", REF, {}, 1,
                         previous={"separation": {"issue": "certificate-audit-error: proof"}}),
                         ("unknown", {}))

    @unittest.skipUnless(LEAN, "requires Lean and mathlib 4.8.0")
    def test_audit_feedback_and_cardinality(self):
        compiler = kernel.basis.with_mathlib(LEAN)
        prefix = "import PlanGraph\nimport GraphTransfer\nimport Pilot\n" + kernel.OPTIONS
        with tempfile.TemporaryDirectory() as cache, proof_limits.proof_window():
            core = kernel._core(LEAN, Path(cache))
            with patch.object(solver_feedback.inputs, "candidates", return_value=PAIRS):
                args = (kernel._proof_result, compiler, core, prefix + REF, REF, {}, 2)
                status, trace = solver_search.separate(*args)
                self.assertNotIn("issue", trace)
                self.assertEqual((status, trace["admitted_indices"]), ("unknown", [1]))
                status, result = solver_search.separate(*args, previous={"separation": trace})
                self.assertEqual((status, result.get("witness_index")), ("different", 0), result)
                restricted = REF.replace("d.level = 0", "d.level = 0 ∧ d.allowed")
                status, result = solver_search.separate(*args[:3], prefix + restricted, restricted,
                                                        {}, 2, previous=PREVIOUS)
                self.assertEqual((status, result.get("admitted_inputs")), ("unknown", 0), result)
            imports = "".join(f"import {m}\n" for m in solver_cardinality.IMPORTS)
            for rows, wanted in ((ROWS, "equivalent"), (ROWS.replace("x i ≤ 1", "x i ≤ 0"), "unknown"),
                                 (ROWS.replace("then 1 else 0", "then 1 else 1"), "unknown")):
                source = imports + prefix + rows + solver_cardinality.source(rows, {})
                self.assertEqual(kernel._proof_result(compiler, core, source), (wanted, None, None))


if __name__ == "__main__":
    unittest.main()
