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
        report = {"passed": True, "feasibility_passed": True,
                  "objective_verified": True, "verified_objective": -9}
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
        report["verified_objective"] = 0
        self.assertEqual(compare()["gap"], 0)
        instance.write_bytes(b'{"input": 2}')
        self.assertIsNone(compare()["gap"])

    def benchmark(self, name, meta, **extra):
        instance = self.work / "instance.json"
        instance.write_bytes(b"{}")
        ref = dict(instance_sha256=evaluator.digest(instance), **extra)
        if meta is not None:
            ref["benchmark"] = meta
        (self.work / name).write_text(json.dumps(ref), encoding="utf8")

    def score(self, value, **changes):
        report = dict(passed=True, instance_matched=True, feasibility_passed=True,
                      objective_verified=True, verified_objective=value)
        report.update(changes)
        return evaluator.compare(self.work / "instance.json", self.work / "optimal_solution.json", report)

    def test_optimum_in_bounds_file(self):
        self.benchmark("bounds.json", dict(type="optimal", sense="min", value="15/2"),
                       lower_bound=7, upper_bound=8)
        score = self.score(9, optimality_passed=True)
        self.assertEqual((score["optimum"], score["gap"]), (7.5, 0.2))
        self.assertFalse(score["optimality_passed"])
        self.assertTrue(score["feasibility_passed"])

    def test_proof_and_nested_metadata(self):
        self.benchmark("optimal_solution.json", None, objective_value=99)
        self.benchmark("proof.json", dict(type="optimal", sense="max", value=100))
        self.assertAlmostEqual(self.score(90)["gap"], 0.1)
        (self.work / "proof.json").unlink()
        self.benchmark("optimal_solution.json", None, representation={
            "benchmark": dict(type="optimal", sense="max", value=100)})
        self.assertAlmostEqual(self.score(90)["gap"], 0.1)

    def test_single_gap_for_intervals(self):
        for direction, objective, target in [("min", -6, -10), ("max", -12, -8)]:
            with self.subTest(direction=direction):
                self.benchmark("optimal_solution.json", dict(
                    type="optimal", sense=direction, lower_bound="-10", upper_bound="-8"),
                    objective_value=-9)
                result = self.score(objective, absolute_gap="1/10")
                self.assertEqual(result["gap"], abs(objective-target) / abs(target))
                self.assertIsNone(result["optimality_passed"])
                self.assertIsNone(result["optimum"])
                self.assertEqual(result["reference_value"], target)
                self.assertFalse(any(token in key for key in result
                                     for token in ("endpoint", "bound", "lower", "upper")))

    def test_numeric_reference_is_not_an_optimality_proof(self):
        self.benchmark("reference_solution.json", dict(
            type="reference", sense="max", value=10, lower_bound=9, upper_bound=10))
        result = self.score(10)
        self.assertEqual(result["gap"], 0)
        self.assertTrue(result["reference_passed"])
        self.assertIsNone(result["optimality_passed"])
        self.assertIsNone(result["optimum"])
        self.assertFalse(self.score(9)["reference_passed"])
        self.assertEqual(self.score(9, verified_optimum=12)["gap"], 0.25)

    def test_reference_value_uses_objective_direction(self):
        for sense, equal, better, worse in [
                ("min", 10, 9, 11), ("max", 10, 11, 9)]:
            with self.subTest(sense=sense):
                self.benchmark("reference_solution.json", dict(
                    type="reference", sense=sense, value=10))
                self.assertTrue(self.score(equal)["reference_passed"])
                self.assertTrue(self.score(better)["reference_passed"])
                self.assertFalse(self.score(worse)["reference_passed"])
                self.assertIsNone(self.score(equal)["optimality_passed"])

    def test_narrow_bounds(self):
        for sense, lo, hi, target, better, worse in [
                ("max", 100, 100.5, 100, 100.1, 99),
                ("min", -100, -99.5, -99.5, -99.6, -99)]:
            self.benchmark("bounds.json", dict(type="bounds", sense=sense, lower_bound=lo, upper_bound=hi))
            for value, expected in [(better, True), (target, True), (worse, False)]:
                with self.subTest(sense=sense, value=value):
                    score = self.score(value)
                    self.assertIs(score["bound_passed"], expected)
                    self.assertEqual(score["reference_value"], target)
                    self.assertIsNone(score["gap"])
                    self.assertIsNone(score["optimality_passed"])
                    self.assertTrue(score["feasibility_passed"])
            self.assertIsNone(self.score(better, objective_verified=False)["bound_passed"])
            self.assertIsNone(self.score(better, check_completed=False)["bound_passed"])

    def test_threshold_and_exact_values(self):
        self.benchmark("bounds.json", dict(type="bounds", sense="min", lower_bound=99, upper_bound=100))
        self.assertNotIn("bound_passed", self.score(100))
        self.assertAlmostEqual(self.score(100)["gap"], 1 / 99)
        self.benchmark("bounds.json", dict(type="bounds", sense="max", lower_bound="1/3",
                                           upper_bound="1001/3000"))
        self.assertTrue(self.score("1/3")["bound_passed"])
        self.assertFalse(self.score("0.33333333333333333333")["bound_passed"])
        self.assertTrue(self.score(0, objective_exact="0.33333333333333333334")["bound_passed"])
        self.benchmark("bounds.json", dict(type="optimal", sense="max", lower_bound=100, upper_bound=100.5))
        self.assertAlmostEqual(self.score(100)["gap"], .5 / 100.5)

    def test_closed_bounds_are_optima(self):
        for sense, lo, hi, target, worse in [("min", 0, 0, 0, 1), ("max", "3/2", "1.5", 1.5, 1)]:
            with self.subTest(sense=sense):
                self.benchmark("bounds.json", dict(type="bounds", sense=sense, lower_bound=lo, upper_bound=hi))
                score = self.score(target)
                self.assertNotIn("bound_passed", score)
                self.assertEqual((score["optimum"], score["gap"]), (target, 0))
                self.assertTrue(score["optimality_passed"])
                self.assertFalse(self.score(worse)["optimality_passed"])
                self.assertIsNone(self.score(target, feasibility_passed=False)["optimality_passed"])

    def test_closed_component_optimum(self):
        self.benchmark("bounds.json", dict(type="bounds", sense="max",
                                           lower_bound={"a": "3/2", "b": 5},
                                           upper_bound={"a": 1.5, "b": 5}))
        tie = self.score(None, verified_components={"a": 1.5, "b": 5})
        self.assertTrue(tie["optimality_passed"])
        self.assertEqual(tie["gap"], 0)
        self.assertNotIn("bound_passed", tie)
        self.assertFalse(self.score(None, verified_components={"a": 1, "b": 5})["optimality_passed"])
        self.assertIsNone(self.score(None, verified_components={"a": 1.5})["optimality_passed"])

    def test_bound_ties_for_estimates_and_roundoff(self):
        self.benchmark("bounds.json", dict(type="bounds", sense="max", lower_bound=100,
                                           upper_bound=100.5, objective_tolerance_ulps=1))
        self.assertTrue(self.score(None, verified_estimate=100)["bound_passed"])
        tie = self.score(99.99999999999999)
        self.assertTrue(tie["equal_within_tolerance"])
        self.assertTrue(tie["bound_passed"])
        self.assertFalse(self.score(99.99999999999999, objective_exact="99.99999999999999")["bound_passed"])

    def test_narrow_components_and_intervals(self):
        self.benchmark("bounds.json", dict(type="bounds", sense="max",
                                           lower_bound={"a": 100, "b": 200}, upper_bound={"a": 100.1, "b": 201}))
        def result(values):
            return self.score(None, verified_components=values)
        self.assertTrue(result({"a": 100.1, "b": 201})["bound_passed"])
        self.assertTrue(result({"a": 100, "b": 201})["bound_passed"])
        self.assertFalse(result({"a": 99, "b": 201})["bound_passed"])
        self.assertIsNone(result({"a": 101})["bound_passed"])
        self.assertIsNone(result({"a": 100, "b": 201})["gap"])
        self.benchmark("bounds.json", dict(type="bounds", sense="min", lower_bound=100, upper_bound=100.5))
        for limits, expected in [([100.1, 100.4], True), ([100.4, 100.6], None),
                                 ([None, 100.5], True), ([100.5, None], None), ([100.6, None], False)]:
            score = self.score(None, verified_objective_interval=limits)
            self.assertIs(score["bound_passed"], expected)
            self.assertIsNone(score["gap"])

    def test_timetable_rounding(self):
        self.benchmark("bounds.json", dict(type="bounds", sense="min", objective_scale=14364000,
                                           lower_bound=0.5501730019493168, upper_bound="225791/410400"))
        self.assertTrue(self.score(0.5501730019493168)["bound_passed"])
        self.assertFalse(self.score(0.5501730019493168 + 1 / 14364000)["bound_passed"])
        self.assertTrue(self.score(0.5501730019493168 - 1 / 14364000)["bound_passed"])
        self.assertTrue(self.score(0.5501730019493168, objective_exact="0.5501730019493168")["bound_passed"])

    def test_unverified_or_mismatched_scores(self):
        self.benchmark("bounds.json", dict(type="optimal", sense="max", value=100,
                                           scope="finite_instance"))
        for changes in (dict(instance_matched=False), dict(objective_verified=False),
                        dict(feasibility_passed=False), dict(check_completed=False),
                        dict(objective_sense="min"), dict(scope="another_model"),
                        dict(instance_sha256="different"), dict(bound_type="upper_bound")):
            with self.subTest(changes=changes):
                self.assertIsNone(self.score(90, **changes)["gap"])
        self.benchmark("bounds.json", dict(type="optimal", sense="max", value=100),
                       array_sha256="abc")
        self.assertEqual(self.score(90, array_sha256="def")["gap_reason"], "reference_array_mismatch")

    def test_high_precision_and_zero(self):
        large = 10**300
        self.benchmark("bounds.json", dict(type="optimal", sense="min",
                                          value=f"{large+1}/{large}"))
        score = self.score(1, objective_exact=f"{large+2}/{large}")
        self.assertGreater(score["gap"], 0)
        self.assertFalse(score["optimality_passed"])
        self.benchmark("bounds.json", dict(type="optimal", sense="max", value=0))
        self.assertEqual(self.score(0)["gap"], 0)
        self.assertIsNone(self.score(-1)["gap"])

    def test_no_assumed_scalar(self):
        self.benchmark("bounds.json", dict(type="optimal", sense="min", value="path-dependent"))
        self.assertIsNone(self.score(1)["gap"])
        self.assertIsNone(self.score(1, optimality_passed=True, optimality_checked=True)["gap"])
        self.benchmark("bounds.json", dict(type="optimal", sense="min", lower_bound=10, upper_bound=9))
        self.assertIsNone(self.score(10)["gap"])


    def test_certified_components(self):
        self.benchmark("bounds.json", dict(type="bounds", sense="max",
                                           lower_bound={"a": 5, "b": 6}, upper_bound={"a": 10, "b": 8}))
        report = self.score(None, verified_components={"a": "19/2", "b": 6})
        self.assertEqual(report["gap"], 0.25)
        self.assertIsNone(report["optimality_passed"])
        self.assertIsNone(self.score(None, verified_components={"a": 7})["gap"])
        self.assertIsNone(self.score(None, verified_components={"a": 8, "b": 6}, passed=False)["gap"])

    def test_policy_cost_and_statistics(self):
        self.benchmark("bounds.json", dict(type="bounds", sense="min", lower_bound=8, upper_bound=11))
        self.assertEqual(self.score(None, verified_objective_interval=[9, 10])["gap"], 0.25)
        self.assertIsNone(self.score(None, verified_objective_interval=[10, 9])["gap"])
        self.assertIsNone(self.score(None, verified_objective_interval=[9, None])["gap"])
        self.assertEqual(self.score(None, verified_estimate=9)["gap_kind"], "sample_mean")
        self.assertIsNone(self.score(None, verified_estimate=9)["optimality_passed"])
        self.benchmark("bounds.json", dict(type="bounds", sense="max", lower_bound=-12, upper_bound=-8))
        self.assertEqual(self.score(None, verified_objective_interval=[-10, None])["gap"], 0.25)
        self.benchmark("bounds.json", dict(type="optimal", sense="min", value=0))
        self.assertIsNone(self.score(5)["gap"])
        self.assertEqual(self.score(5)["absolute_gap"], 5)

    def test_verified_input_pair(self):
        self.benchmark("bounds.json", dict(type="bounds", sense="min", lower_bound=10, upper_bound=12))
        paired = dict(instance_sha256="full", published_instance_sha256=evaluator.digest(self.work / "instance.json"),
                      published_input_verified=True, evaluation_input_verified=True)
        self.assertEqual(self.score(11, **paired)["gap"], 0.1)
        paired["evaluation_input_verified"] = False
        self.assertIsNone(self.score(11, **paired)["gap"])


if __name__ == "__main__":
    unittest.main()
