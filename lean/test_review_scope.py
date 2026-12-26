"""Scope tests for reviewed Lean theorems. No historical submissions required."""

import json
import os
import shutil
import subprocess
import unittest
from unittest.mock import patch

import evaluate  # Registers the local referee imports.
from whole import effective_search, reviewed_proofs

LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
FILES = reviewed_proofs.HERE


def reviewed_source(pid):
    # Inspect what the public referee sends to Lean, including the final audit.
    with patch.object(effective_search, "_replay") as replay:
        result = reviewed_proofs.prove(pid, None, None, "", "WholeReference.model p", {})
    return result, replay.call_args.args[2], replay.call_args.args[3]


class ScopeTests(unittest.TestCase):
    def test_every_conditional_certificate_checks_direction(self):
        scopes = json.loads((FILES / "proof_scopes.json").read_text(encoding="utf8"))
        for pid, spec in scopes.items():
            if spec["status"] == "conditional-equivalence":
                with self.subTest(pid=pid):
                    _, text, names = reviewed_source(pid)
                    self.assertIn("reviewedSense", names)
                    self.assertIn("(gold p).sense = (submitted p).sense", text)
                    self.assertIn("#print axioms reviewedSense", text)

    def test_recurrence_is_not_a_finding_on_submitted_constraints(self):
        result, text, _ = reviewed_source("P0502")
        self.assertEqual(result["status"], "partial-lemma")
        claim = text.split("theorem effective :", 1)[1]
        self.assertIn("(submitted Epoch.p).observe", claim)
        self.assertNotIn("Epoch.stages", claim)
        self.assertNotIn("Epoch.source", claim)

    def check_mutation(self, text, correct, altered):
        for literal, expected in [(correct, True), (altered, False)]:
            result = subprocess.run(
                [LEAN, "--stdin"],
                input=text.replace("$CURRENT", literal),
                capture_output=True,
                encoding="utf8",
                timeout=30,
            )
            self.assertEqual(result.returncode == 0, expected, result.stdout + result.stderr)
            if expected:
                self.assertNotIn("sorryAx", result.stdout)

    @unittest.skipUnless(LEAN, "Lean executable required")
    def test_reversed_direction_cannot_pass_pointwise_proof(self):
        _, source, _ = reviewed_source("P0027")
        text = (
            """
abbrev GParam := Unit
structure M where
  sense : Bool
def gold (_ : GParam) : M := ⟨false⟩
def submitted (_ : GParam) : M := ⟨$CURRENT⟩
theorem effective (_ : GParam) : ∀ _ : Unit, True := fun _ => trivial
"""
            + source[source.index("theorem reviewedSense") :]
        )
        self.check_mutation(text, "false", "true")

    @unittest.skipUnless(LEAN, "Lean executable required")
    def test_completion_requires_visible_report(self):
        # Keep exactly the same raw trajectory and feasible decisions and
        # suppress only the publicly reported completion in the second run.
        source = (FILES / "P0495.lean").read_text(encoding="utf8")
        text = (
            """
noncomputable section
abbrev Plan := Bool → Bool → List Nat
structure M where
  accepts : Unit → Prop
  feasible : Unit → Plan → Prop
  observe : Unit → Plan → Plan
def gold (_ : Unit) : M := ⟨fun _ => True, fun _ y => ∀ a b, y a b = [], fun _ y => y⟩
def submitted (_ : Unit) : M := ⟨fun _ => True, fun _ _ => True, fun _ y => $CURRENT⟩
namespace ActualTrip
def par := ()
def d := ()
def fake : Nat := 1
def plan : Plan := fun _ _ => [fake]
theorem admitted : (gold par).accepts d := trivial
theorem accepted : (submitted par).feasible d plan := trivial
def reportsCompletion (r : List Nat) := ∃ w ∈ r, w = 1
theorem replayNoCompletion (_ _ : Bool) (r : List Nat) (h : r = []) :
    ¬ reportsCompletion r := by simp [reportsCompletion,h]
"""
            + source[source.index("theorem businessDifference") :]
        )
        self.check_mutation(text, "y", "(fun _ _ => [])")


if __name__ == "__main__":
    unittest.main()
