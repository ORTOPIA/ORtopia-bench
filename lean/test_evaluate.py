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
from whole import replay_interfaces


class EvaluationTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.example = evaluate.HERE / "whole/examples/P0450.json"

    def cli(self, *args, code=0):
        run = subprocess.run([sys.executable, "-B", str(evaluate.HERE / "evaluate.py"), *args],
                             cwd=self.root, capture_output=True)
        self.assertEqual(run.returncode, code, run.stderr.decode(errors="replace"))
        return json.loads(run.stdout)

    def test_public_inputs_and_contracts(self):
        folders = evaluate.judge.problem_folders()
        self.assertEqual(len(folders), 206)
        self.assertEqual(self.cli("--list"), sorted(folders))
        for pid, folder in folders.items():
            with self.subTest(pid=pid):
                for lang in ("zh", "en"):
                    bundle = evaluate.input_bundle(pid, folder, lang)
                    self.assertEqual(bundle["problem"], pid)
                    self.assertEqual(bundle["version"], "whole-model-1")
                    self.assertTrue(bundle["coordinates"])
                    self.assertTrue(bundle["statement"].strip())
                sense = replay_interfaces.opposite_direction(pid, folder)
                raw = json.dumps(replay_interfaces.control(sense)).encode()
                self.assertEqual(evaluate.judge.validate_submission(pid, raw)["stage"], "valid-syntax")

    def test_export_and_validate(self):
        data = self.cli("P0450", "--input", "--lang", "zh")
        self.assertEqual(data["language"], "zh")
        self.assertEqual(data["coordinates"]["problem"], "P0450")
        receipt = self.cli("P0450", str(self.example), "--validate-only")
        self.assertEqual((receipt["stage"], receipt["whole"]), ("valid-syntax", "not-graded"))

    def test_batch(self):
        shutil.copyfile(self.example, self.root / "P0450.json")
        (self.root / "P0007.json").write_bytes(b'{}')
        result = self.cli("--batch", str(self.root), "--validate-only")
        self.assertEqual(result["stage_counts"], {"invalid-submission": 1, "valid-syntax": 1})
        self.assertEqual(result["whole_counts"], {"not-graded": 2})
        self.assertEqual(result["evaluator_errors"], [])

    def test_missing_compiler_is_an_error(self):
        receipt = self.cli("P0450", str(self.example), "--lean", str(self.root / "absent"), code=2)
        self.assertEqual((receipt["stage"], receipt["whole"]), ("dependency-unavailable", "not-graded"))

    @unittest.skipUnless(os.getenv("LEAN_BIN") or shutil.which("lean"), "requires Lean and mathlib 4.8.0")
    def test_whole_model_and_wrong_direction(self):
        self.assertEqual(self.cli("P0450", str(self.example))["whole"], "equivalent")
        model = json.loads(self.example.read_bytes())
        model["sense"] = "max"
        wrong = self.root / "P0450.json"
        wrong.write_text(json.dumps(model), encoding="utf-8")
        result = self.cli("--batch", str(self.root))
        self.assertEqual(result["whole_counts"], {"different": 1})
        self.assertEqual(result["evaluator_errors"], [])


if __name__ == "__main__":
    unittest.main()
