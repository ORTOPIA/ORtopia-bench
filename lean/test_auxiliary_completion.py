"""Keep a completed model's proof separate from the unmodified graph."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

import evaluate
import proof_limits
from unified import real31_extra
from whole import basis, reviewed_proofs


def log(names):
    return "".join(f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
                   for name in names)


class AuxiliaryCompletionTests(TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)
        (self.work / "Submission.lean").write_bytes(b"current candidate")
        (self.work / "WholeReference.lean").write_bytes(b"current reference")
        self.compiler = basis.rows.LeanWithImports("lean", ())

    def test_completion_observes_real_submission_and_preserves_declared_score(self):
        for pid in reviewed_proofs.COMPLETIONS:
            gate, names = reviewed_proofs.completion_gate(pid)
            self.assertIn("(submitted p).observe d z.1", gate)
            self.assertIn("value d z := (submitted p).value d z.1", gate)
            self.assertIn("sense := (submitted p).sense", gate)
            self.assertIn("∃ a, (completed p).feasible d (y,a)", gate)
            self.assertIn("PlanGraph.Equivalent (WholeReference.model p) (completed p)", gate)
            for out in (log(names[:1]), log(names[1:]), log(names).replace("propext", "sorryAx")):
                with self.subTest(problem=pid), self.assertRaises(ValueError):
                    reviewed_proofs.completion_evidence(pid, self.work, out)
        with patch.object(reviewed_proofs, "HERE", self.work):
            (self.work / "Completion23.lean").write_text("changed", encoding="utf8")
            with self.assertRaises(ValueError):
                reviewed_proofs.completion_gate("P0023")

    def check_binding(self, pid, proof, out):
        gate, names = reviewed_proofs.completion_gate(pid)
        self.assertEqual(proof["theorems"], names)
        self.assertEqual(proof["gate_sha256"], sha256(gate.encode()).hexdigest())
        self.assertEqual(proof["audit_sha256"], sha256(out.encode()).hexdigest())
        self.assertEqual(proof["compiled_submission_sha256"], sha256(b"current candidate").hexdigest())
        self.assertEqual(proof["reference_sha256"], sha256(b"current reference").hexdigest())
        self.assertEqual(proof["criterion"], "decoded-plan-and-value")
        self.assertEqual(proof["scope"], "auxiliary-completion")

    def test_normalized_graph_alone_is_insufficient(self):
        previous = ["effective", "normalizedBoth"]
        gate, names = reviewed_proofs.completion_gate("P0023")
        out = log(previous + names)
        args = ("P0023", self.compiler, self.work, "", "WholeReference.model p", {})
        with proof_limits.proof_window(), patch.object(
                basis.rows, "run_lean", side_effect=[log(previous), log(previous), out]) as run:
            self.assertNotIn("recovery_proof", reviewed_proofs.prove(*args))
            self.assertNotIn(gate, run.call_args.args[-1])
            fixed = reviewed_proofs.prove(*args)
            self.assertIn(gate, run.call_args.args[-1])
            self.assertNotIn("reviewedBoth", fixed["theorems"])
            self.check_binding("P0023", fixed["recovery_proof"], out)

    def test_cost_and_projection_alone_are_insufficient(self):
        previous = ["threshold31", "graph31"]
        gate, names = reviewed_proofs.completion_gate("P0470")
        out = log(previous + names)
        args = ("P0470", self.work, self.compiler)
        with proof_limits.proof_window(), patch.object(
                basis.rows, "run_lean", side_effect=[ValueError("changed"), log(previous), out]) as run:
            partial = real31_extra.check_ready(*args)
            self.assertEqual(partial["whole"], "different")
            self.assertNotIn("recovery_proof", partial["effective_check"]["fixed"])
            self.assertNotIn(gate, run.call_args.args[-1])
            receipt = real31_extra.check_ready(*args)
            self.assertIn(gate, run.call_args.args[-1])
            self.assertEqual(receipt["whole"], "different")
            self.assertEqual(receipt["strict_check"]["theorems"], ["graph31"])
            proof = receipt["effective_check"]["fixed"]["recovery_proof"]
            self.check_binding("P0470", proof, out)
