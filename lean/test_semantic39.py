"""Integration boundaries for the live counterexample and recovery gates."""
from copy import deepcopy
from hashlib import sha256
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import evaluate
from unified import automatic, native39, real31_extra, semantic39


class DecisionTests(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.work = Path(folder.name)
        for name in ("Submission", "WholeReference"):
            (self.work / (name + ".lean")).write_bytes(name.encode())
        self.pid = "P0092"
        self.src, self.targets = real31_extra.source(self.pid)
        self.log = "".join("'" + n + "' depends on axioms: [propext]\n" for n in self.targets)
        fixed = {}
        native39.attach(self.pid, fixed, self.src, self.log, self.targets, self.work)
        self.receipt = dict(
            problem=self.pid, interface="default", criterion="lean-plan-1",
            stage="lean", whole="different", strict_result="not-passed",
            proof_route="threshold-witness", submission_sha256=sha256(b"new").hexdigest(),
            effective_check={"fixed": fixed},
            lean_binding={k: fixed[k] for k in ("compiled_submission_sha256", "reference_sha256")},
        )

    def decision(self, receipt):
        return automatic.attach(receipt, self.pid, b"new")["automatic_check"]

    def test_active_same_input_witness(self):
        d = self.decision(self.receipt)
        self.assertEqual(d["reason"], "same-input-counterexample")
        self.assertEqual(d["criterion"], "same-input-feasibility")
        self.assertFalse(d["certifies_manuscript"])
        self.assertNotIn("refutes_public_graph_only", d)
        summary = evaluate.batch_report([self.receipt], [])
        self.assertEqual(summary["semantic_proof_counts"], {"feasibility": 1})
        self.assertEqual(summary["graph_only_undetermined"], 0)

    def test_stale_mislabeled_or_missing_evidence(self):
        for key, bad in (
            ("problem", "P0158"), ("audited", False), ("interface", "r20"),
            ("kind", "recovery"), ("detail", "other"), ("theorems", ["graph31"]),
            ("reference_sha256", "c"*64), ("compiled_submission_sha256", "d"*64),
            ("source_sha256", "1"*64), ("audit_sha256", "2"*64),
        ):
            r = deepcopy(self.receipt)
            r["effective_check"]["fixed"]["semantic39"][key] = bad
            with self.subTest(key=key):
                self.assertEqual(self.decision(r)["verdict"], "fail")
                self.assertNotIn("semantic_evidence", r["supplemental_evidence"])
        for key in ("lean_binding", "effective_check"):
            r = deepcopy(self.receipt)
            r.pop(key)
            self.assertEqual(self.decision(r)["reason"], "equivalence-refuted")
            self.assertEqual(self.decision(r)["public_graph_verdict"], "fail")
        r = dict(self.receipt, variants={"A": "different", "B": "different"})
        self.assertEqual(self.decision(r)["verdict"], "fail")
        self.assertNotIn("semantic_evidence", r["supplemental_evidence"])
        self.assertEqual(evaluate.batch_report([r], [])["graph_only_undetermined"], 0)

    def test_no_audit_no_verdict(self):
        for log in ("", self.log*2, self.log.splitlines()[0],
                    self.log.replace("propext", "sorryAx"),
                    self.log.replace("propext", "unproved"),
                    self.log + "warning: declaration uses 'sorry'"):
            fixed = {}
            native39.attach(self.pid, fixed, self.src, log, self.targets, self.work)
            self.assertNotIn("semantic39", fixed)
        with patch("proof_limits.expired", return_value=True):
            self.assertIsNone(semantic39.certify(self.pid, "feasibility", self.src,
                              self.log, self.targets, models=self.work, detail="expired"))
        for src, names in ((self.src + "altered", self.targets), (self.src, ["graph31"])):
            fixed = {}
            native39.attach(self.pid, fixed, src, self.log, names, self.work)
            self.assertNotIn("semantic39", fixed)

    def test_scope_entries_remain_auditable(self):
        from unified import scoped39, r20semantic39
        for pid in scoped39._ROUTES:
            src, kind, names, detail = scoped39._gate(pid)
            self.assertIn(kind, semantic39.CRITERIA)
            self.assertTrue(detail)
            for name in names:
                self.assertIn("#print axioms " + name, src)
        for pid in r20semantic39._PHYSICAL:
            self.assertTrue(r20semantic39._manuscript(pid))
