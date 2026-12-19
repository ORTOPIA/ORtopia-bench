"""Regression checks for the public replay and solution-checking CLI."""
from pathlib import Path
import json
import subprocess
import sys
import tempfile
import unittest

import evaluate_solution as evaluator


class EvaluationTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.work = Path(temp.name)

    def cli(self, *args, code=0):
        proc = subprocess.run([sys.executable, "-B", str(Path(evaluator.__file__).resolve()),
                               "P0543", "small", "I001", "--solution", "answer.json", *args],
                              cwd=self.work, capture_output=True, timeout=60)
        self.assertEqual(proc.returncode, code, (proc.stdout, proc.stderr))
        return json.loads(proc.stdout)

    def test_replay_and_recheck(self):
        solver = evaluator.ROOT / "tools/examples/solve_p0543.py"
        replay = self.cli("--solver", solver)
        self.assertTrue(replay["replayed"])
        self.assertTrue(replay["passed"])
        self.assertEqual((replay["objective"], replay["optimum"], replay["gap"]), (-2290, -2290, 0))
        saved = self.cli()
        self.assertEqual(saved, dict(replay, replayed=False))
        answer = self.work / "answer.json"
        original = answer.read_bytes()
        self.assertIsNone(self.cli("--solver", solver, code=2)["passed"])
        self.assertEqual(answer.read_bytes(), original)
        doc = json.loads(original)
        doc["value"] += 1
        answer.write_text(json.dumps(doc), encoding="utf8")
        bad = self.cli(code=1)
        self.assertIs(bad["passed"], False)
        self.assertIsNone(bad["gap"])

    def test_compare(self):
        instance = self.work / "instance.json"
        instance.write_bytes(b"{}")
        reference = self.work / "optimal_solution.json"
        report = {"passed": True, "objective": -9}
        def compare():
            return evaluator.compare(instance, reference, report)
        self.assertIsNone(compare()["gap"])
        ref = dict(instance_sha256=evaluator.digest(instance), objective_value=-10,
                   status="optimal", objective_scope="finite_instance")
        reference.write_text(json.dumps(ref), encoding="utf8")
        self.assertEqual(compare()["gap"], 0.1)
        self.assertEqual(compare()["reference_scope"], "finite_instance")
        report["objective_kind"] = "policy_reward_lower_bound"
        self.assertIsNone(compare()["gap"])
        del report["objective_kind"]
        ref["objective_value"] = 0
        reference.write_text(json.dumps(ref), encoding="utf8")
        self.assertIsNone(compare()["gap"])
        report["objective"] = 0
        self.assertEqual(compare()["gap"], 0)
        instance.write_bytes(b'{"input": 2}')
        self.assertIsNone(compare()["gap"])


if __name__ == "__main__":
    unittest.main()
