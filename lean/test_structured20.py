"""Round-trip and perturbation controls for extended model fields."""

from copy import deepcopy
from hashlib import sha256
import json
import os
from pathlib import Path
import tempfile
import unittest

import evaluate
from unified import structured20, r20


class FieldTests(unittest.TestCase):
    def test_all_fields_round_trip(self):
        components = 0
        for pid in sorted(r20.supported()):
            with self.subTest(pid=pid):
                doc = structured20.example(pid)
                shipped = evaluate.HERE / "unified/examples/r20/fields" / f"{pid}.json"
                self.assertEqual(json.loads(shipped.read_bytes()), doc)
                self.assertLessEqual(shipped.stat().st_size, 128000)
                raw = evaluate.json_bytes(doc, compact=True)
                self.assertLessEqual(len(raw), 128000)
                self.assertEqual(r20.check(pid, raw, None, True)["stage"], "valid-syntax")
                source = structured20.compile_fields(pid, json.loads(raw))["structured_source"]
                folder = evaluate.HERE / "unified/late/r20" / pid
                plan = json.loads((folder / "plan.json").read_bytes())
                self.assertEqual(sha256(source.encode()).hexdigest(), plan["hashes"]["Submission.lean"])
                for part, fields in doc["models"].items():
                    components += 1
                    self.assertEqual(set(fields), set(structured20.FIELDS))
                    for field in fields:
                        alternate = deepcopy(doc)
                        row = alternate["models"][part]
                        if field == "sense":
                            row[field] = "max" if fields[field] == "min" else "min"
                            if pid == "P0507":
                                with self.assertRaisesRegex(ValueError, "share one optimization direction"):
                                    structured20.compile_fields(pid, alternate)
                                continue
                        else:
                            row[field] = "(" + fields[field] + ")"
                        model = structured20.compile_fields(pid, alternate)
                        self.assertEqual(model["edited_fields"], [part + "." + field])
                        self.assertNotEqual(model["structured_source"], source)
        self.assertEqual(components, 42)

    def test_imported_aliases(self):
        for pid in ("P0082", "P0474", "P0036", "P0167"):
            source = structured20.compile_fields(pid, structured20.example(pid))["structured_source"]
            contract = structured20.input_contract(pid).decode()
            self.assertEqual(r20._has_aliases(source, contract), pid in ("P0036", "P0167"))

    def test_fail_closed(self):
        pid = "P0473"
        doc = structured20.example(pid)

        def rejected(data):
            result = r20.check(pid, evaluate.json_bytes(data), None, True)
            self.assertEqual(result["stage"], "invalid-submission")
            self.assertEqual(result["whole"], "not-graded")

        rejected({**doc, "problem": "P0474"})
        rejected({**doc, "contract_sha256": "0" * 64})
        rejected({**doc, "proof": True})
        for name in structured20.FIELDS:
            invalid = deepcopy(doc)
            del invalid["models"]["primary"][name]
            rejected(invalid)
        for term in ["", 0, [], None, "fun d t => sorry", "WholeReference.model",
                     "import Mathlib", "by exact 0", "fun _ _ => 0\n#check True",
                     "fun _ _ => 0 /- bad -/", '"', "fun _ _ => 0\u0000"]:
            invalid = deepcopy(doc)
            invalid["models"]["primary"]["value"] = term
            rejected(invalid)

    @unittest.skipUnless(os.getenv("LEAN_BIN") and os.getenv("RCO_MATHLIB_ROOT"),
                         "Lean 4.8 and compiled Mathlib required")
    def test_recheck_edited_models(self):
        def run(**fields):
            doc = structured20.example("P0473")
            doc["models"]["primary"].update(fields)
            raw = evaluate.json_bytes(doc, compact=True)
            with tempfile.TemporaryDirectory() as temp:
                path = Path(temp) / "trial.json"
                path.write_bytes(raw)
                receipt = evaluate.evaluate_one("P0473", path, os.environ["LEAN_BIN"], False, "revised")
                self.assertEqual(receipt["interface"], "r20")
                self.assertTrue(receipt["example_based"])
                self.assertEqual(receipt["submission_sha256"], sha256(raw).hexdigest())
                self.assertEqual(set(receipt["edited_fields"]), {"primary." + name for name in fields})
                return receipt

        good = run(observe="fun _ t => (⟨t.1, t.2.1, t.2.2⟩)")
        self.assertEqual((good["stage"], good["whole"]), ("lean", "equivalent"))
        bad = run(sense="max")
        self.assertEqual((bad["stage"], bad["whole"]), ("lean", "different"))
        self.assertNotEqual(good["compiled_submission_sha256"], bad["compiled_submission_sha256"])
        self.assertEqual(run(value="fun d t => False")["stage"], "invalid-submission")


if __name__ == "__main__":
    unittest.main()
