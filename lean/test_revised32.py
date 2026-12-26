"""Ensure R20 interpretation replays bind both current models and keep residual premises."""
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from unified import revised32, r20, late_adapter as late
from whole import basis

COMPILER = basis.rows.LeanWithImports("lean", ())


def audit(names):
    return "".join(f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]\n" for n in names)


class RevisedChecks(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)
        (self.work / "Submission.lean").write_bytes(b"current")
        (self.work / "Submission.olean").write_bytes(b"current object")

    def prepare(self, pid):
        for k, raw in r20._reference(pid).items():
            (self.work / k).write_bytes(raw)
        return [audit(names) for _, _, names in revised32._sources(pid)]

    def run_case(self, pid, logs):
        with patch.object(basis.rows, "run_lean", side_effect=logs):
            return revised32.check_ready(pid, self.work, COMPILER)

    def test_only_pinned_proofs_and_live_models(self):
        for pid in revised32.supported():
            with self.subTest(pid=pid):
                src = list(revised32._sources(pid))
                self.assertEqual([n for n, _, _ in src[:3]], [
                    "InterfaceTest.lean", "CheckSubmission.lean", "Revised32.lean",
                ])
                self.assertIn(b"import Submission", src[1][1])
                self.assertIn(b"(_root_.submitted p).sense", src[2][1])
                info = self.run_case(pid, self.prepare(pid))
                self.assertEqual(info["compiled_submission_sha256"], late._hash(b"current"))
                self.assertEqual(info["reference_sha256"], late._hash((self.work / "WholeReference.lean").read_bytes()))
                self.assertFalse(info["certifies_manuscript"])
                self.assertNotIn("business_status", info)
                self.assertNotIn("whole", info)

    def test_changed_reference_or_missing_object(self):
        logs = self.prepare("P0190")
        (self.work / "WholeReference.lean").write_bytes(b"unregistered version")
        self.assertIsNone(self.run_case("P0190", logs))
        logs = self.prepare("P0190")
        (self.work / "Submission.olean").unlink()
        self.assertIsNone(self.run_case("P0190", logs))

    def test_no_evidence_when_gate_not_audited(self):
        for pid in revised32.supported():
            logs = self.prepare(pid)
            for bad in ("", logs[-1] + logs[-1], logs[-1].replace("propext", "foreignAxiom"),
                        ValueError("no proof for active input")):
                with self.subTest(pid=pid):
                    self.assertIsNone(self.run_case(pid, [*logs[:-1], bad]))

    def test_traffic_requires_involution_and_graph(self):
        info = self.run_case("P0190", self.prepare("P0190"))
        self.assertEqual((info["status"], info["scope"]), ("equivalent", "domain-restricted"))
        self.assertIn("Revised32.involution", info["theorems"])
        self.assertIn("Revised32.preparedRows", info["theorems"])
        self.assertIn("Revised32.preparedGraph", info["theorems"])
        self.assertIn("R15.valid", info["limitation"])

    def test_modes_do_not_prove_raw_equivalence(self):
        info = self.run_case("P0452", self.prepare("P0452"))
        self.assertEqual(info["status"], "local-lemma")
        self.assertFalse(info["applies_to_submission"])
        self.assertIn("Revised32.calibration", info["theorems"])
        self.assertIn("Revised32.operation", info["theorems"])
        self.assertIn("Full452.liveActual", info["theorems"])
        self.assertIn("Full452.whole", info["theorems"])
        self.assertIn("wellFormed d x", revised32._gate("P0452")[0])

    def test_epigraph_comparison_still_needs_policy_feasibility(self):
        info = self.run_case("P0522", self.prepare("P0522"))
        self.assertEqual(info["status"], "local-lemma")
        self.assertFalse(info["applies_to_submission"])
        self.assertIn("Revised32.thresholds", info["theorems"])
        self.assertIn("Revised32.minimum", info["theorems"])
        self.assertIn("Full522.actual", info["theorems"])
        self.assertIn("Full522.domain", info["theorems"])
        self.assertIn("feasible policies", info["limitation"])

