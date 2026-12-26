"""Lean regression tests for the real transfer tactics, without mathlib."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import whole_support as lean
import proof_limits
from whole import general_kernel as kernel, public_model

LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")


class SearchTests(unittest.TestCase):
    def test_immutable_deadline_and_timeout_phase(self):
        def stall(*args):
            with proof_limits.proof_window():
                proof_limits.mark_phase("counterexamples")
                self.assertEqual(proof_limits.timeout_seconds(), 1)
            return {"problem": "example", "stage": "referee-timeout", "whole": "not-graded"}

        with patch.object(public_model, "_dispatch_plan", side_effect=stall), \
                patch.object(proof_limits, "monotonic", side_effect=[0, 3590, 3599, 3600]):
            result = public_model.dispatch("example", b"")
        self.assertEqual(result["timeout_phase"], "counterexamples")
        self.assertEqual(result["proof_timeout_seconds"], 3600)
        self.assertEqual(result["strict_result"], "not-graded")
        self.assertIsNone(proof_limits.current_phase())

    def test_every_trial_requires_an_independent_audit(self):
        first = ("'Trial0.finding' does not depend on any axioms\n"
                 "'Trial0.admitted' does not depend on any axioms\nPilot.Status.unknown\ntrue\nfalse\n")
        second = ("'Trial1.finding' does not depend on any axioms\n"
                  "'Trial1.admitted' does not depend on any axioms\nPilot.Status.different\ntrue\ntrue\n")
        with patch.object(kernel.basis.rows, "run_lean", return_value=first + second):
            self.assertEqual(kernel._proof_result(None, None, "", 2), ("different", (2, 1, 1), None))
        for bad in (second.replace("Trial1", "Trial0"), second.replace("different", "equivalent"),
                    second.replace("true\ntrue", "true"), second.replace("true\ntrue", "false\ntrue"),
                    second.replace("Trial1.admitted", "Trial1.extra"),
                    second.replace("does not depend on any axioms", "depends on axioms: [sorryAx]")):
            with patch.object(kernel.basis.rows, "run_lean", return_value=first + bad):
                status, _, issue = kernel._proof_result(None, None, "", 2)
            self.assertEqual(status, "unknown")
            self.assertTrue(issue.startswith("certificate-audit-error:"))

    def test_local_timeout_does_not_reset_global_deadline(self):
        now = [0]
        with patch.object(proof_limits, "monotonic", side_effect=lambda: now[0]):
            with proof_limits.proof_window():
                with proof_limits.attempt_window(60):
                    now[0] = 59
                    self.assertEqual(proof_limits.timeout_seconds(), 1)
                    with proof_limits.attempt_window(600):
                        self.assertEqual(proof_limits.timeout_seconds(), 1)
                        now[0] = 60
                        with self.assertRaises(subprocess.TimeoutExpired):
                            proof_limits.timeout_seconds()
                self.assertEqual(proof_limits.timeout_seconds(), 3540)
                now[0] = 3599
                with proof_limits.attempt_window(600):
                    self.assertEqual(proof_limits.timeout_seconds(), 1)

    def test_retry_only_accepts_a_new_certificate(self):
        interface = ("WholeReference", "Nat", "Nat", "Nat", "Nat", {"fixed": "reference p"})
        model = dict(raw_type="Nat", feasible="True", observe="x", value="x", sense="min")
        for problem in ("recursion-depth", "attempt-timeout"):
            outcomes = [("unknown", None, problem), ("different", None, None)]
            with proof_limits.proof_window(), tempfile.TemporaryDirectory() as path, \
                    patch.object(kernel.basis.rows, "run_lean", return_value=""), \
                    patch.object(kernel, "_proof_result", side_effect=outcomes) as run:
                work = Path(path)
                (work / "WholeReference.lean").write_text("", encoding="utf8")
                result = kernel._one("P0450", work, None, interface, model)
            self.assertIn("maxRecDepth", run.call_args_list[1].args[2])
            self.assertEqual(result["whole"], "different")
            self.assertEqual(result["additional_counterexamples"]["rules"]["fixed"]["fast_search_issue"],
                             problem)

    def test_failed_batch_is_replayed_individually(self):
        # Reject the entire failed process. Only an independently verified
        # replay of the second seed should identify that seed as a witness.
        interface = ("WholeReference", "Nat", "Nat", "Nat", "Nat", {"fixed": "reference p"})
        model = dict(raw_type="Nat", feasible="True", observe="x", value="x", sense="min")
        outcomes = [("unknown", None, None), ("unknown", None, "proof-search-error: bad trial"),
                    ("unknown", (1, 0, None), None), ("different", (1, 1, 0), None)]
        with proof_limits.proof_window(), tempfile.TemporaryDirectory() as path, \
                patch.object(kernel, "get_budget", return_value=4), \
                patch.object(kernel.basis.rows, "run_lean", return_value=""), \
                patch.object(kernel, "_proof_result", side_effect=outcomes) as run:
            work = Path(path)
            (work / "WholeReference.lean").write_text("", encoding="utf8")
            result = kernel._one("P0450", work, None, interface, model)
        self.assertEqual([args.args[-1] for args in run.call_args_list[1:]], [4, 1, 1])
        self.assertEqual(result["whole"], "different")
        trials = result["additional_counterexamples"]["rules"]["fixed"]
        self.assertEqual((trials["attempted"], trials["completed"]), (2, 2))
        self.assertEqual(trials["witness_seed"], {"parameter": 2, "input": 0, "raw_plan": 1})


@unittest.skipUnless(LEAN, "requires Lean 4.8")
class GraphTransferTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.work = Path(tmp.name)
        shutil.copyfile(HERE / "GraphTransfer.lean", cls.work / "GraphTransfer.lean")
        lean.run_lean(LEAN, cls.work, ["-o", "GraphTransfer.olean", "GraphTransfer.lean"])

    def check(self, source):
        return lean.run_lean(LEAN, self.work, ["--stdin"], "import GraphTransfer\n" + source)

    def test_bidirectional_and_backtracking(self):
        output = self.check("""
theorem regroup (p q : Nat → Prop) (f g : Nat → Nat) :
    (∀ i, p i → q i ∧ f i = g i) ↔
    ((∀ i, p i → g i = f i) ∧ (∀ i, p i → q i ∧ q i)) := by
  constructor <;> intro h <;> ortopia_from h

theorem rollback (P Q : Prop) (h : P ∧ Q) : Q ∧ P := by
  first
  | ortopia_try 50000 =>
    constructor
    · exact h.2
    · fail "discard partial progress"
  | ortopia_try 50000 => ortopia_from h

#print axioms regroup
#print axioms rollback
""")
        lean.audit(output, ["regroup", "rollback"])
        for name in ("regroup", "rollback"):
            self.assertIn(f"'{name}' does not depend on any axioms", output)

    def test_missing_condition_and_changed_objective(self):
        for claim in (
            "(P Q : Prop) (h : P) : P ∧ Q",
            "(P Q : Prop) (h : P → Q) : Q",
            "(x y : Nat) (h : x = y) : x = y + 1",
        ):
            with self.subTest(claim=claim), self.assertRaisesRegex(ValueError, "no matching constraint"):
                self.check(f"example {claim} := by ortopia_from h\n")

    def test_exhausted_allowance_rejects_even_trivial_goal(self):
        with self.assertRaisesRegex(ValueError, "no local effort remaining"):
            self.check("example : True := by ortopia_try 0 => trivial\n")

    def test_real_heartbeat_exhaustion_allows_fallback(self):
        self.check("""
example (P : Prop) (h : P) : P := by
  first
  | ortopia_try 1 => repeat' (apply id)
  | exact h
""")

    def test_generated_transfer_and_counterexample_batch(self):
        compiler = kernel._core(LEAN, self.work / "cache")
        prefix = "import PlanGraph\nimport GraphTransfer\nimport Pilot\n" + kernel.OPTIONS + """
abbrev GParam := Nat
abbrev GInput (_ : Nat) := Nat
abbrev GPlan (_ : Nat) := Nat
abbrev GValue (_ : Nat) := Nat
def reference (_ : Nat) : ModelJudge.Model Nat Nat Nat where
  Raw := fun _ => Nat
  accepts := fun _ => True
  feasible := fun d x => ∀ i : Nat, (x = d + i → i = x ∧ d = x)
  observe := fun _ x => x
  value := fun d x => d + x
  sense := .min
def submitted (_ : Nat) : ModelJudge.Model Nat Nat Nat where
  Raw := fun _ => Nat
  accepts := fun _ => True
  feasible := fun d x => (∀ i : Nat, x = d + i → x = d) ∧ (∀ i : Nat, x = d + i → x = i)
  observe := fun _ x => x
  value := fun d x => x + d
  sense := .min
"""
        args = ("P0450", "reference p", ["reference"], [])
        self.assertEqual(kernel._proof_result(LEAN, compiler, prefix + kernel._find(*args)),
                         ("equivalent", None, None))
        trials = "".join(kernel._sample_source(*args, seed, i)
                         for i, seed in enumerate(list(kernel._seeds())[:4]))
        self.assertEqual(kernel._proof_result(LEAN, compiler, prefix + trials + "end\n", 4),
                         ("unknown", (4, 4, None), None))
        # Only a fully admitted input can refute inclusion. In this pair
        # the first trial is excluded by the reference, the second is valid.
        negative = prefix.replace("accepts := fun _ => True", "accepts := fun d => d = 1")
        feasible = iter(("True", "False"))
        negative = "\n".join("  feasible := fun _ _ => " + next(feasible)
                             if line.startswith("  feasible :=") else line
                             for line in negative.splitlines()) + "\n"
        probes = "".join(kernel._sample_source(*args, (1, i, 1), i) for i in range(2))
        self.assertEqual(kernel._proof_result(LEAN, compiler, negative + probes + "end\n", 2),
                         ("different", (2, 1, 1), None))
