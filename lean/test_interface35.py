"""Recovery must be complete, audited and about the current models."""
from copy import deepcopy
from hashlib import sha256
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import auto_check
import evaluate
from unified import automatic, recovery35, semantic32


def models():
    return {"compiled_submission_sha256": "1"*64, "reference_sha256": "2"*64}


def live():
    fixed = dict(**models(), scope="plan-decoder", status="unknown",
                 gate_sha256="3"*64, audit_sha256="4"*64)
    proof = dict(fixed, status="equivalent", criterion="decoded-plan-and-value",
                 source_sha256=recovery35.PINS["Public"], scope="public-plan-decoder",
                 input="identity", theorems=["ortopiaRecovery"])
    return dict(problem="P0112", stage="lean", whole="different",
                strict_result="not-passed", business_status="equivalent",
                criterion="lean-plan-1", interface="default",
                proof_route="decision-transfer", lean_binding=models(),
                recovery_proof=proof, effective_check={"fixed": fixed},
                submission_sha256=sha256(b"current").hexdigest())


def check(r, data=b"current"):
    return automatic.attach(r, r["problem"], data)["automatic_check"]


class InterfaceTests(unittest.TestCase):
    def test_identity_refutation_remains_visible(self):
        r = live()
        old = deepcopy(r)
        decision = check(r)
        self.assertEqual(decision["verdict"], "fail")
        self.assertEqual(decision["public_graph_verdict"], "fail")
        self.assertEqual(decision["reason"], "equivalence-refuted")
        self.assertEqual(r["supplemental_evidence"]["reason"], "full-recovery-proved")
        self.assertFalse(r["supplemental_evidence"]["scoring"])
        self.assertEqual(r["business_status"], "different")
        self.assertEqual(r["recovery_proof"], old["recovery_proof"])
        counts = evaluate.batch_report([r], [])
        self.assertEqual(counts["whole_counts"], {"different": 1})
        self.assertEqual(counts["recovery_counts"], {})
        self.assertEqual(counts["supplemental_evidence_counts"], {"full-recovery-proved": 1})
        self.assertEqual(counts["automatic_counts"], {"fail": 1})

    def test_stale_or_weaker_proofs_never_pass(self):
        for key, value in (
            ("compiled_submission_sha256", "8"*64), ("reference_sha256", "9"*64),
            ("scope", "joint-volume-and-cost"), ("scope", "catalog-preserving-all-actions"),
            ("status", "unknown"), ("gate_sha256", "5"*64), ("theorems", ["ortopiaTransfer"]),
            ("source_sha256", "0"*64), ("criterion", "local"), ("input", "restricted"),
        ):
            r = live()
            r["recovery_proof"][key] = value
            with self.subTest(key=key):
                self.assertEqual(check(r)["public_graph_verdict"], "fail")
                self.assertEqual(check(r)["verdict"], "fail")
            self.assertNotEqual(r["supplemental_evidence"]["reason"], "full-recovery-proved")
        for field in ("lean_binding", "recovery_proof", "effective_check"):
            r = live()
            r.pop(field)
            self.assertEqual(check(r)["public_graph_verdict"], "fail")
            self.assertEqual(check(r)["verdict"], "fail")
            self.assertNotEqual(r["supplemental_evidence"]["reason"], "full-recovery-proved")
        self.assertEqual(check(live(), b"new")["verdict"], "error")
        for stage in ("valid-syntax", "referee-timeout", "invalid-submission",
                      "evaluator-error", "certificate-audit-error"):
            self.assertNotEqual(check(dict(live(), stage=stage))["verdict"], "pass")
        self.assertNotEqual(check(dict(live(), variants={"a":"equivalent", "b":"different"}))
                            ["verdict"], "pass")

    def test_encoded_goal_reads_live_input_output_and_exact_value(self):
        for pid in semantic32._ENCODINGS:
            body = semantic32._encoded_graph(pid)
            for expr in ("ref.accepts d", "candidate.feasible (encode d)",
                         "candidate.observe (encode d) y", "candidate.value (encode d) y",
                         "_root_.WholeReference.model p", "_root_.submitted"):
                self.assertIn(expr, body)
            r = dict(live(), problem=pid)
            del r["recovery_proof"]
            proof = dict(**models(), status="equivalent", criterion="PlanGraph.Equivalent",
                         scope="lossless-decoder", route="interpreted-graph",
                         recovery_claim=body.strip(), applies_to_submission=True, audited=True,
                         module_sha256={"Repair":"5"*64}, log_sha256={"Repair":"6"*64},
                         theorems=["R15.result", "R15.senses32", "R15.observed32",
                                   "R15.compared32", "R15.recovered35"])
            r["semantic_check"] = proof
            self.assertEqual(check(r)["verdict"], "fail")
            self.assertEqual(r["supplemental_evidence"]["reason"], "full-recovery-proved")
            for field, val in [("scope", "domain-restricted"), ("scope", "alternative-reference"),
                               ("scope", "standard-interpretation"), ("scope", "retranslation"),
                               ("log_sha256", {}), ("theorems", proof["theorems"][:-1]),
                               ("recovery_claim", "other"), ("audited", False)]:
                q = dict(r, semantic_check=dict(proof, **{field: val}))
                self.assertEqual(check(q)["public_graph_verdict"], "fail")
                self.assertEqual(check(q)["verdict"], "fail")
                self.assertNotEqual(q["supplemental_evidence"]["reason"], "full-recovery-proved")

    def test_old_receipt_does_not_suppress_check(self):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            src, dst = folder / "input", folder / "private"
            src.mkdir()
            (src / "P0112.json").write_bytes(b"current")
            name = sha256(b"current").hexdigest()+".json"
            legacy = dst / "default/P0112" / name
            legacy.parent.mkdir(parents=True)
            legacy.write_bytes(b"legacy")
            with patch.object(evaluate, "evaluate_bytes", return_value=automatic.attach(
                    live(), "P0112", b"current")) as run:
                for _ in range(2):
                    auto_check.run(src, dst, "default", "unused", 1, 0.1, once=True)
                self.assertEqual(run.call_count, 1)
            self.assertTrue((dst / auto_check.EDITION / "default/P0112" / name).is_file())
            self.assertEqual(legacy.read_bytes(), b"legacy")
