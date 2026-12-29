"""Require a second, model-bound theorem when the public plan graph differs."""
from copy import deepcopy
from hashlib import sha256
from pathlib import Path
import subprocess
import tempfile
from unittest import TestCase
from unittest.mock import patch

from unified import automatic, reform38, templates
from whole import basis


def audit(names):
    return "".join(f"'{key}' depends on axioms: [propext, Classical.choice, Quot.sound]\n" for key in names)


def verdict(receipt):
    result = automatic.attach(dict(receipt), receipt["problem"], b"current")
    return dict(result["automatic_check"], diagnostic=result["supplemental_evidence"])


class ReformulationTests(TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.work = Path(folder.name)
        (self.work / "Submission.lean").write_bytes(b"current")
        (self.work / "WholeReference.lean").write_bytes(b"reference")

    def simulated_replay(self, pid):
        parent = reform38._ROUTES[pid][0]
        src, names = reform38.gate(pid)
        self.assertIn("Reform38.valid", names)
        self.assertIn("WholeReference.model", src)
        self.assertIn("_root_.submitted", src)
        output = audit([*parent, *names])
        with patch.object(basis.rows, "run_lean", return_value=output) as run:
            code, log, proof = reform38.attempt(pid, "base", parent, "lean", self.work)
            run.assert_called_once_with("lean", self.work, ["--stdin"], "base\n" + src)
        self.assertEqual(proof["gate_sha256"], sha256(code.encode()).hexdigest())
        self.assertEqual(proof["audit_sha256"], sha256(log.encode()).hexdigest())
        return proof

    def test_unproved_and_prior_business_claims_never_authorize_a_pass(self):
        for pid in sorted(reform38.supported()):
            with self.subTest(pid=pid):
                proof = self.simulated_replay(pid)
                binding = {k: proof[k] for k in ("compiled_submission_sha256", "reference_sha256")}
                fixed = dict(binding, gate_sha256=proof["gate_sha256"], audit_sha256=proof["audit_sha256"])
                r = dict(problem=pid, stage="lean", interface="default", criterion="lean-plan-1",
                         whole="different", strict_result="not-passed", business_status="equivalent",
                         submission_sha256=sha256(b"current").hexdigest(), lean_binding=binding,
                         effective_check={"fixed": fixed})
                required = reform38._ROUTES[pid][0]
                if required == reform38._TRANSFER:
                    r["proof_route"] = "decision-transfer"
                    fixed.update(theorems=list(required), modules=templates.index()[pid][0]["modules"])
                elif required == reform38._THRESHOLDS:
                    r["proof_route"] = "threshold-witness"
                    fixed.update(theorems=["threshold31"])
                    r["strict_check"] = dict(theorems=["graph31"], audit_sha256=proof["audit_sha256"])
                else:
                    fixed.update(theorems=list(required), proof=pid + ".lean")
                self.assertEqual(verdict(r)["public_graph_verdict"], "fail")
                self.assertEqual(verdict(r)["verdict"], "fail")
                fixed["reformulation_proof"] = proof
                result = verdict(r)
                self.assertEqual(result["diagnostic"]["reason"], "valid-reformulation-proved")
                self.assertEqual(result["verdict"], "fail")
                self.assertFalse(result["diagnostic"]["scoring"])
                self.assertEqual(result["public_graph_verdict"], "fail")
                self.assertFalse(result["certifies_manuscript"])
                for key in proof:
                    changed = deepcopy(r)
                    del changed["effective_check"]["fixed"]["reformulation_proof"][key]
                    self.assertNotEqual(verdict(changed)["diagnostic"]["reason"], "valid-reformulation-proved", key)
                for key in binding:
                    changed = deepcopy(r)
                    changed["lean_binding"][key] = "4" * 64
                    self.assertNotEqual(verdict(changed)["verdict"], "pass")
                for changes in (dict(variants={"fixed": "different"}), dict(objective_obstruction=True),
                                dict(stage="referee-timeout"), dict(submission_sha256="1" * 64)):
                    self.assertNotEqual(verdict(dict(r, **changes))["verdict"], "pass")

    def test_timeout_missing_or_ambiguous_axiom_audit_falls_back(self):
        for pid in sorted(reform38.supported()):
            parent = reform38._ROUTES[pid][0]
            _, names = reform38.gate(pid)
            args = (pid, "base", parent, "lean", self.work)
            good = audit([*parent, *names])
            for log in ("", audit(parent), audit(names), good + audit(names), good + "sorryAx",
                        good.replace("Quot.sound", "newAxiom")):
                with patch.object(basis.rows, "run_lean", return_value=log):
                    self.assertIsNone(reform38.attempt(*args))
            with patch.object(basis.rows, "run_lean", side_effect=subprocess.TimeoutExpired("lean", 1)):
                self.assertIsNone(reform38.attempt(*args))
            with patch.dict(reform38._PINS, {pid: "0" * 64}):
                with patch.object(basis.rows, "run_lean") as run:
                    self.assertIsNone(reform38.attempt(*args))
                    run.assert_not_called()
