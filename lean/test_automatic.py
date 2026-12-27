import io
import json
from contextlib import redirect_stdout
from hashlib import sha256
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import auto_check
import evaluate
from unified import automatic, structured20


class AutoTest(unittest.TestCase):
    def sample(self, **updates):
        r = dict(problem="P0450", stage="lean", interface="default",
                 criterion="lean-plan-1", submission_sha256=sha256(b"current").hexdigest(),
                 whole="equivalent", strict_result="correct")
        r.update(updates)
        return automatic.attach(r, "P0450", b"current")["automatic_check"]

    def test_only_live_proof_decides(self):
        self.assertEqual(self.sample()["verdict"], "pass")
        for key in ({"stage": "invalid-submission"}, {"stage": "valid-syntax"},
                    {"stage": "referee-timeout"}, {"stage": "certificate-audit-error"},
                    {"stage": "unsupported"}, {"criterion": "other"},
                    {"submission_sha256": "old"}, {"problem": "P0010"},
                    {"whole": "unknown", "business_status": "equivalent"},
                    {"strict_result": "unknown"}, {"interface": "r20"},
                    {"whole": "convention-dependent"},
                    {"variants": {"a": "equivalent", "b": "different"}}):
            self.assertNotIn(self.sample(**key)["verdict"], ("pass", "fail"))
        result = self.sample(whole="different", strict_result="not-passed",
                             business_status="equivalent-under-interpretation")
        self.assertEqual(result["public_graph_verdict"], "fail")
        self.assertEqual(result["verdict"], "undetermined")
        self.assertFalse(result["certifies_manuscript"])
        self.assertEqual(result["business_status"], "equivalent-under-interpretation")
        self.assertTrue(result["refutes_public_graph_only"])

    def test_unmodified_component(self):
        result = self.sample(example_based=True, edited_fields=["general.value"],
                             scored_edited_fields=[], scored_components=["primary"])
        self.assertTrue(result["unmodified_example"])
        self.assertEqual(result["scored_components"], ["primary"])

    def test_no_proof_for_valid_syntax_or_a_forged_receipt(self):
        model = (evaluate.HERE / "whole/examples/P0450.json").read_bytes()
        valid = evaluate.evaluate_bytes("P0450", model, None, True)
        self.assertEqual(valid["automatic_check"]["verdict"], "not-run")
        invalid = evaluate.evaluate_bytes("P0450", json.dumps(self.sample()).encode(), None)
        self.assertEqual(invalid["automatic_check"]["verdict"], "invalid")
        totals = evaluate.batch_report([valid, invalid], [])["automatic_counts"]
        self.assertEqual(totals, {"not-run": 1, "invalid": 1})

    def test_failure_to_load_lean_is_not_a_negative_decision(self):
        doc = structured20.example("P0473")
        r = evaluate.evaluate_bytes("P0473", evaluate.json_bytes(doc), "not-a-lean-executable",
                                    interface="revised")
        self.assertEqual(r["interface"], "r20")
        self.assertEqual(r["automatic_check"]["verdict"], "error")


class InboxTest(unittest.TestCase):
    def setUp(self):
        d = tempfile.TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.out = Path(d.name) / "private"
        self.inbox = Path(d.name) / "inbox"
        self.inbox.mkdir()

    def drain(self):
        with redirect_stdout(io.StringIO()):
            return auto_check.run(self.inbox, self.out, "default", "unused", 3, 0.1, once=True)

    def test_disjoint_directories(self):
        with self.assertRaises(ValueError):
            auto_check.run(self.inbox, self.inbox / "private", "default", None, 1, 1, once=True)

    def test_independent_submitters_edits_and_restart(self):
        files = []
        for folder in ("a", "b"):
            d = self.inbox / folder
            d.mkdir()
            p = d / "P0450.json"
            p.write_bytes(b"{}")
            files.append(p)
        (self.inbox / "P0450.json.tmp").write_bytes(b"{}")
        (self.inbox / "P0450.json").write_bytes(b" " * 128001 + b"{}")
        with patch.object(evaluate, "evaluate_bytes", wraps=evaluate.evaluate_bytes) as check:
            self.assertEqual(self.drain(), 0)
            self.assertEqual(check.call_count, 3)
            self.assertEqual(self.drain(), 0)
            self.assertEqual(check.call_count, 3)
            files[0].write_bytes(b'{"whole":"equivalent","stage":"lean"}')
            self.assertEqual(self.drain(), 0)
            self.assertEqual(check.call_count, 4)
        receipts = list(self.out.rglob("*.json"))
        self.assertEqual(len(receipts), 4)
        for path in receipts:
            r = json.loads(path.read_bytes())
            self.assertEqual(r["automatic_check"]["verdict"], "invalid")
            self.assertEqual(r["submission_sha256"], path.stem)

    def test_replacement_during_proof_is_a_separate_job(self):
        p = self.inbox / "P0450.json"
        p.write_bytes(b"one")

        def check(pid, data, lean, interface):
            if data == b"one":
                p.write_bytes(b"two")
            return {"automatic_check": {"verdict": "invalid"}, "read": data.decode()}

        with patch.object(evaluate, "evaluate_bytes", side_effect=check):
            self.assertEqual(self.drain(), 0)
        self.assertEqual({json.loads(f.read_bytes())["read"] for f in self.out.rglob("*.json")},
                         {"one", "two"})


if __name__ == "__main__":
    unittest.main()
