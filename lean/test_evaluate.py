"""Public CLI regression tests. The catalogue checks only need Python."""
from pathlib import Path
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest

import evaluate
from whole import replay_extensions, replay_interfaces


class EvaluationTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.example = evaluate.HERE / "whole/examples/P0450.json"

    def cli(self, *args, code=0, error=None):
        run = subprocess.run([sys.executable, "-B", str(evaluate.HERE / "evaluate.py"), *args],
                             cwd=self.root, capture_output=True)
        self.assertEqual(run.returncode, code, run.stderr.decode(errors="replace"))
        if error is not None:
            self.assertIn(error, run.stderr.decode(errors="replace"))
            return
        return json.loads(run.stdout)

    def test_public_inputs_and_contracts(self):
        folders = evaluate.judge.problem_folders()
        index = json.loads((evaluate.HERE.parent / "tools/generators/problem_index.json").read_bytes())
        self.assertEqual(len(folders), 250)
        self.assertEqual(set(folders), set(index))
        self.assertEqual(self.cli("--list"), sorted(folders))
        for pid, folder in folders.items():
            with self.subTest(pid=pid):
                for lang in ("zh", "en"):
                    bundle = evaluate.input_bundle(pid, folder, lang)
                    self.assertEqual(bundle["problem"], pid)
                    self.assertEqual(bundle["version"], "whole-model-1")
                    self.assertNotIn("coordinates", bundle)
                    self.assertTrue(bundle["statement"].strip())
                sense = replay_interfaces.opposite_direction(pid, folder)
                raw = json.dumps(replay_interfaces.control(sense)).encode()
                self.assertEqual(evaluate.judge.validate_submission(pid, raw)["stage"], "valid-syntax")

    def test_extension_fixtures(self):
        for pid in replay_extensions.IDS:
            self.assertTrue(evaluate.judge.public_contract(pid)["reference_scope"])
            cases = replay_extensions.cases(pid)
            self.assertEqual(cases.keys(), replay_extensions.EXPECTED.keys())
            for name, doc in cases.items():
                with self.subTest(pid=pid, case=name):
                    receipt = evaluate.judge.validate_submission(pid, json.dumps(doc).encode())
                    self.assertEqual(receipt["stage"], "valid-syntax", receipt)

    def test_export_and_validate(self):
        data = self.cli("P0450", "--input", "--lang", "zh")
        self.assertEqual(data["language"], "zh")
        self.assertNotIn("coordinates", data)
        schema = self.cli("P0450", "--schema")
        self.assertEqual(schema["problem"], "P0450")
        self.assertTrue(all(v["meaning"] for v in schema["fields"].values()))
        receipt = self.cli("P0450", str(self.example), "--validate-only")
        self.assertEqual((receipt["stage"], receipt["whole"]), ("valid-syntax", "not-graded"))

    def test_batch(self):
        shutil.copyfile(self.example, self.root / "P0450.json")
        (self.root / "P0007.json").write_bytes(b'{}')
        result = self.cli("--batch", str(self.root), "--validate-only")
        self.assertEqual(result["stage_counts"], {"invalid-submission": 1, "valid-syntax": 1})
        self.assertEqual(result["whole_counts"], {"not-graded": 2})
        self.assertEqual(result["evaluator_errors"], [])
        self.assertEqual(len(result["missing"]), 248)
        self.assertNotIn("P0007", result["missing"])

    def test_full_export_and_batch(self):
        target = self.root / "prompts"
        result = self.cli("--export-all", str(target), "--lang", "zh")
        self.assertEqual(result["exported"], 250)
        self.assertEqual(sorted(p.stem for p in target.glob("*.json")), self.cli("--list"))
        bundle = json.loads((target / "P0543.json").read_bytes())
        self.assertEqual(bundle, self.cli("P0543", "--input", "--lang", "zh"))
        self.assertEqual(set(bundle), {"problem", "language", "statement", "version"})
        schemas = self.root / "schemas"
        self.assertEqual(self.cli("--export-schemas", str(schemas))["exported"], 250)
        for path in schemas.glob("*.json"):
            schema = json.loads(path.read_bytes())
            self.assertNotRegex(json.dumps(schema, ensure_ascii=False), r"[\u3400-\u9fff]", path.stem)
            for field in schema["fields"].values():
                self.assertRegex(field["meaning"], "[A-Za-z]")
        self.assertEqual(json.loads((schemas / "P0543.json").read_bytes()), self.cli("P0543", "--schema"))
        self.cli("--export-all", str(target), code=2, error="new writable directory")
        self.cli("--batch", str(evaluate.HERE / "whole/examples"), "--require-all", "--validate-only",
                 code=2, error="Missing submissions")
        for pid, folder in evaluate.judge.problem_folders().items():
            doc = replay_interfaces.control(replay_interfaces.opposite_direction(pid, folder))
            (self.root / f"{pid}.json").write_text(json.dumps(doc), encoding="utf8")
        report = self.cli("--batch", str(self.root), "--jobs", "3", "--require-all", "--validate-only")
        self.assertEqual(report["missing"], [])
        self.assertEqual(report["stage_counts"], {"valid-syntax": 250})
        self.assertEqual([r["problem"] for r in report["results"]], self.cli("--list"))

    def test_missing_meanings_block_every_route(self):
        def check(doc, field):
            data = json.dumps(doc).encode()
            for receipt in (evaluate.judge.validate_submission("P0450", data),
                            evaluate.judge.evaluate("P0450", data, None)):
                self.assertEqual((receipt["stage"], receipt["whole"]), ("invalid-submission", "not-graded"))
                self.assertIn(field, receipt["reason"])

        for field, edit in [
            ("axes.i", lambda d: d["axes"].pop("i")),
            ("roots.raw", lambda d: d["roots"].clear()),
            ("bindings.limit", lambda d: d["bindings"].pop("limit")),
            ("bindings.price", lambda d: d["bindings"].update(price="WholeReference.Plan.marginal")),
            ("bindings.use", lambda d: d["bindings"]["use"].update(meaning="consumption")),
            ("formulas[0]", lambda d: d["formulas"][0].pop("meaning")),
            ("formulas[5]", lambda d: d["formulas"][5].update(meaning="  ")),
            ("formulas[6]", lambda d: d["formulas"][6].update(meaning="objective")),
            ("bindings.WholeReference.Plan.offset", lambda d: d["formulas"][-1].update(
                expr=["field", ["raw"], "WholeReference.Plan.offset"])),
            ("roots.raw.fst", lambda d: d.update(observe=["fst", ["raw"]])),
            ("bindings.secret", lambda d: d.update(raw_type=["typeField", ["parameter"], "secret"])),
        ]:
            with self.subTest(field=field):
                doc = json.loads(self.example.read_bytes())
                edit(doc)
                check(doc, field)
        check(dict(version="whole-model-1", sense="max", accepts=["true"], feasible=["true"], value=0), "formulas")
        check(dict(version="formula-meaning-1", sense="min", axes={"a": "  "}, symbols=[], formulas=[]), "axes.a")

    def test_missing_compiler_is_an_error(self):
        receipt = self.cli("P0450", str(self.example), "--lean", str(self.root / "absent"), code=2)
        self.assertEqual((receipt["stage"], receipt["whole"]), ("dependency-unavailable", "not-graded"))

    @unittest.skipUnless(os.getenv("LEAN_BIN") or shutil.which("lean"), "requires Lean and mathlib 4.8.0")
    def test_whole_model_and_wrong_direction(self):
        receipt = self.cli("P0450", str(self.example))
        self.assertEqual((receipt["whole"], receipt["criterion"], receipt["proof_timeout_seconds"]),
                         ("equivalent", "lean-plan-1", 3600))
        model = json.loads(self.example.read_bytes())
        model["sense"] = "max"
        wrong = self.root / "P0450.json"
        wrong.write_text(json.dumps(model), encoding="utf-8")
        result = self.cli("--batch", str(self.root))
        self.assertEqual(result["criterion"], "lean-plan-1")
        self.assertEqual(result["whole_counts"], {"different": 1})
        self.assertEqual(result["evaluator_errors"], [])


    @unittest.skipUnless(os.getenv("LEAN_BIN") or shutil.which("lean"), "requires Lean and mathlib 4.8.0")
    def test_input_filter_and_feasibility_are_distinct(self):
        model = json.loads(self.example.read_bytes())
        extra = {"kind": "input", "meaning": "额外的输入筛选条件", "expr": ["false"]}
        model["formulas"].append(extra)
        submitted = self.root / "P0450.json"
        for kind, expected in (("input", "equivalent"), ("constraint", "different")):
            extra["kind"] = kind
            submitted.write_text(json.dumps(model), encoding="utf-8")
            result = self.cli("P0450", str(submitted))
            self.assertEqual((result["scope"], result["whole"]), ("reference-only", expected), result)


if __name__ == "__main__":
    unittest.main()
