"""Regression checks for operator binding and explicit proof scope."""
from hashlib import sha256
import json
import unittest

import evaluate
from unified import automatic, counter41


class ReferenceRows(unittest.TestCase):
    def test_source_and_targets(self):
        self.assertEqual(set(counter41.PINS), set(counter41.CASES))
        for pid in counter41.PINS:
            code, names = counter41._source(pid)
            self.assertIn(counter41.CASES[pid][0], names)
            self.assertIn("import Submission", code)

    def test_no_implicit_extension(self):
        for pid in counter41.FIELDS:
            self.assertFalse(counter41._applicable(pid, None))
            self.assertEqual(counter41.declarations(pid, None), "")
            with self.assertRaises(ValueError):
                counter41.validate(pid, {})
        with self.assertRaises(ValueError):
            counter41.validate("P0505", {"diffusion_low_if": "lt", "sampled_low_if": "le",
                                        "verdict": "fail"})
        with self.assertRaises(ValueError):
            counter41.validate("P0505", {"diffusion_low_if": "lt\naxiom injected : False",
                                        "sampled_low_if": "lt"})
        with self.assertRaises(ValueError):
            counter41.validate("P0465", {"diffusion_low_if": "lt", "sampled_low_if": "lt"})

    def test_corrected_rule_changes_lean(self):
        for pid, field, before, after in [
            ("P0505", "diffusion_low_if", "w < z", "w ≤ z"),
            ("P0498", "feature_arguments", "phi a b", "phi a 0"),
        ]:
            schema = counter41.FIELDS[pid]
            rows = {k: v[0] for k, v in schema.items()}
            self.assertIn(before, counter41.declarations(pid, rows))
            rows[field] = schema[field][1]
            self.assertIn(after, counter41.declarations(pid, rows))
        self.assertFalse(counter41._applicable(
            "P0498", dict(feature_arguments="context-and-posted-price", post_exploration="algorithm-1")))

    def test_graph_alone_cannot_grade_new_rows(self):
        fields = dict(diffusion_low_if="lt", sampled_low_if="lt")
        raw = json.dumps(dict(mathematical_rows=fields)).encode()
        packet = dict(problem="P0505", interface="default", criterion="lean-plan-1",
                      mathematical_rows=fields, stage="lean", whole="equivalent",
                      strict_result="correct", submission_sha256=sha256(raw).hexdigest())
        check = automatic.attach(packet, "P0505", raw)["automatic_check"]
        self.assertEqual(check["verdict"], "undetermined")
        self.assertEqual(check["public_graph_verdict"], "pass")
        packet["counterexample41"] = {"audited": True, "problem": "P0505"}
        self.assertIsNone(counter41.classify(packet, raw))
        self.assertIsNone(counter41.classify(packet, raw + b" "))
