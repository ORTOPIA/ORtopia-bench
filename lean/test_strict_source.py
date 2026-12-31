"""Fail closed on changed evidence or changes to the scope of a proof."""
import json
import unittest
from unittest.mock import patch

import evaluate
from whole import strict_source as sc


class SourceChecks(unittest.TestCase):
    def test_reviewed_modules(self):
        extensions = json.loads((sc.HERE / "strict_extensions/index.json").read_bytes())
        for pid, spec in sc.registry().items():
            self.assertNotIn("verdict", spec)
            self.assertNotIn("result", spec)
            if spec["version"] == "parameterized-math-1":
                for field in ("source_sha256", "reference_modules", "submission_sha256"):
                    self.assertEqual(spec[field], extensions[pid][field])
            if "modules" not in spec:
                self.assertEqual(extensions[pid]["scope"], "typed-extension")
                continue
            self.assertTrue(spec["formula_ids"])
            modules = dict(sc.bridge_modules(pid, spec))
            self.assertIn(b"def Preserves", modules["Manuscript"])
            self.assertIn(b"#print axioms Manuscript.rejected", modules["Manuscript"])
            broken = dict(spec, modules={**spec["modules"], "Manuscript": "0"*64})
            with self.assertRaises(ValueError):
                list(sc.bridge_modules(pid, broken))

    def test_input_binding(self):
        doc = b'{"version":"whole-model-1"}'
        original = b'{"version":"structured-math-1","formulas":[{"id":"fee","latex":"K>0"}]}'
        binding = dict(version="whole-model-1", original_sha256=sc.digest(original),
                       submission_sha256=sc.digest(doc), formula_ids=["fee"])
        self.assertIn("fee", sc.bind("P0001", doc, original, binding)[1])
        for a, b in [(doc, original.replace(b">0", b">=0")), (doc+b" ", original), (doc, None)]:
            with self.assertRaises(ValueError):
                sc.bind("P0001", a, b, binding)

    def test_no_receipt_without_live_check(self):
        p = next(iter(sc.registry()))
        with patch.object(sc.basis.rows, "run_lean") as run:
            receipt = evaluate.evaluate_bytes(p, b"{}", "lean", original=b"{}", strict_source=True)
            self.assertEqual(receipt["whole"], "unknown")
            self.assertEqual(receipt["strict_source"]["status"], "unverified")
            self.assertNotIn("certificate", receipt)
            run.assert_not_called()

    def test_decision_requires_a_unique_marker(self):
        for verdict in ("equivalent", "different"):
            self.assertEqual(sc.decision("diagnostic\nstrict-source:"+verdict+"\n"), verdict)
        for text in ("", "strict-source:maybe", "strict-source:equivalent\nstrict-source:different"):
            with self.assertRaises(ValueError):
                sc.decision(text)

    def test_component_is_not_a_complete_target(self):
        for scope in ("component", "observation-type", "other"):
            with self.assertRaises(ValueError):
                sc.target(scope)
        for scope in ("projection-necessity", "strict-family", "manuscript-projection"):
            src = sc.target(scope)
            self.assertIn(b"SourceContract.Matches", src)
            self.assertIn(b"#print axioms checkedStrictSource", src)
            self.assertIn(b"#print axioms checkedDecision", src)
            self.assertNotIn(b"sorry", src)

    def test_native_route_is_unchanged(self):
        with patch.object(sc, "evaluate", side_effect=AssertionError):
            for source in (False, True):
                receipt = evaluate.evaluate_bytes("P0001", b"{}", None, True if not source else False,
                                                  strict_source=source)
                self.assertNotEqual(receipt.get("mode"), "strict-source")
