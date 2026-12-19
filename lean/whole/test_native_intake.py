"""Regression tests for native formulas, finite domains and whole-model transfers."""

from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "evaluation/meaning_pilot"))
from syntax import preflight
from whole import native_case, native_finite


def doc_and_point():
    doc = dict(
        version="formula-meaning-1",
        sense="min",
        axes={"P": "paths", "L": "legs"},
        symbols=[
            dict(id="x", kind="decision", sort="number", axes=["P"], meaning="shipment")
        ],
        formulas=[
            dict(
                id="qty",
                kind="objective",
                meaning="quantity",
                expr=[
                    "sum",
                    "i",
                    "L",
                    [
                        "sumIn",
                        "j",
                        "P",
                        "i",
                        ["mul", ["indexValue", "j"], ["at", "x", "j"]],
                    ],
                ],
            ),
            dict(
                id="domain",
                kind="constraint",
                meaning="shipments nonnegative",
                expr=["all", "j", "P", ["ge", ["at", "x", "j"], 0]],
            ),
        ],
    )
    point = dict(
        axes={"P": [3, 8], "L": [-1]},
        fields={"x": ["1/3", 1]},
        subsets=[dict(parent_axis="L", axis="P", members=[[3]])],
    )
    return doc, point


class NativeTests(unittest.TestCase):
    def test_filtered_sum_and_numeric_labels(self):
        doc, point = doc_and_point()
        self.assertEqual(native_case.run_case(doc, point, preflight)["objective"], "1")
        point["subsets"][0]["members"] = [[8]]
        self.assertEqual(native_case.run_case(doc, point, preflight)["objective"], "8")

    def test_rejected_decision(self):
        doc, point = doc_and_point()
        point["fields"]["x"] = [-1, 1]
        self.assertEqual(
            native_case.run_case(doc, point, preflight)["constraint_checks"], ["domain"]
        )

    def test_absent_member_relation(self):
        doc, point = doc_and_point()
        point["subsets"] = []
        with self.assertRaises(ValueError):
            native_case.run_case(doc, point, preflight)

    def test_undefined_is_not_zero(self):
        doc, point = doc_and_point()
        doc["formulas"][0]["expr"] = ["div", 1, 0]
        self.assertIsNone(native_case.run_case(doc, point, preflight)["objective"])

    def test_guarded_undefined(self):
        doc, point = doc_and_point()
        doc["formulas"][0]["expr"] = ["ifProp", ["lt", 0, 1], 1, ["div", 1, 0]]
        self.assertEqual(native_case.run_case(doc, point, preflight)["objective"], "1")

    def test_unfixed_lift(self):
        expr = ["eq", ["at", "aux"], 0]
        self.assertIs(
            native_finite.evaluate(expr, {}, {"aux": native_finite.UNKNOWN}, {}, {}),
            native_finite.UNKNOWN,
        )
        self.assertIs(
            native_finite.evaluate(
                ["and", ["lt", 1, 0], expr], {}, {"aux": native_finite.UNKNOWN}, {}, {}
            ),
            False,
        )

    def test_native_undefined_symbol(self):
        doc, point = doc_and_point()
        doc["formulas"][0]["expr"] = ["at", "other"]
        with self.assertRaises(ValueError):
            native_case.run_case(doc, point, preflight)

    def test_axis_order(self):
        doc, point = doc_and_point()
        point["fields"]["x"] = [1]
        with self.assertRaises(ValueError):
            native_case.run_case(doc, point, preflight)

    def test_public_finite_cli(self):
        import json
        import subprocess
        import tempfile

        doc, point = doc_and_point()
        with tempfile.TemporaryDirectory() as name:
            folder = Path(name)
            model = folder / "model.json"
            case = folder / "case.json"
            model.write_text(json.dumps(doc), encoding="utf8")
            case.write_text(json.dumps(point), encoding="utf8")
            output = subprocess.check_output(
                [
                    sys.executable,
                    str(ROOT / "whole/native_case.py"),
                    str(model),
                    str(case),
                ]
            )
            self.assertEqual(json.loads(output)["objective"], "1")

    def test_native_contract_and_blind_validate(self):
        import json
        import judge
        from whole import native_intake
        from unittest.mock import patch

        doc, _ = doc_and_point()
        doc["axes"] = {"P": "路径", "L": "航段"}
        doc["symbols"][0]["meaning"] = "运输量"
        doc["formulas"][0]["meaning"] = "按航段加权的运输量"
        doc["formulas"][1]["meaning"] = "各路径的运输量非负"
        folder = judge.problem_folders()["P0198"]
        self.assertIn(
            "formula-meaning-1",
            judge.problem_status("P0198", folder)["accepted_input_formats"],
        )
        with patch.object(
            native_intake,
            "reference_sense",
            side_effect=AssertionError("reference lookup during syntax check"),
        ):
            result = judge.validate_submission("P0198", json.dumps(doc).encode())
        self.assertEqual(result["stage"], "valid-syntax")
        self.assertNotIn("reference_sense", result.get("native", {}))

    def test_symbolic_match_depends_on_the_actual_expressions(self):
        import judge
        from whole import native_symbolic as symbolic

        for pid, stage in [
            ("P0198", "symbolic-whole-proof"),
            ("P0029", "conditional-symbolic-match"),
        ]:
            spec = symbolic.SIGNATURES[pid]
            doc = {
                "version": "formula-meaning-1",
                "sense": "min",
                "axes": {v: k for k, v in spec["axes"].items()},
                "symbols": [dict(f, meaning=m) for m, f in spec["fields"].items()],
                "formulas": [
                    dict(id="row" + str(i), kind=k, meaning=n, expr=e)
                    for i, (k, n, e) in enumerate(symbolic.MODELS[pid]())
                ],
            }
            folder = judge.problem_folders()[pid]
            self.assertEqual(symbolic.match(pid, doc, folder)["stage"], stage)
            next(r for r in doc["formulas"] if r["kind"] == "objective")["expr"] = 0
            self.assertIsNone(symbolic.match(pid, doc, folder))


if __name__ == "__main__":
    unittest.main()
