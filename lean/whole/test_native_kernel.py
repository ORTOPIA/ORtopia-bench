"""Regression checks for candidate coordinate compilation and objective graph lifting."""

from copy import deepcopy
import os
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "evaluation/meaning_pilot"))
import judge
from whole import native_kernel


def example(pid="P0274"):
    profile = native_kernel.PROFILES[pid]
    axes = {value: key for key, value in profile["axes"].items()}
    fields = [
        dict(id=f"s{i}", kind=r["kind"], sort=r["sort"], meaning=text, axes=r["axes"])
        for i, (text, r) in enumerate(profile["fields"].items())
    ]
    return dict(
        version="formula-meaning-1",
        sense="min",
        axes=axes,
        symbols=fields,
        formulas=[
            dict(id="value", meaning="constant cost", kind="objective", expr=0),
            dict(id="ok", meaning="all plans", kind="constraint", expr=["true"]),
        ],
    )


def graph():
    doc = example()
    doc["symbols"].append(
        dict(id="z", kind="decision", sort="number", axes=[], meaning="report")
    )
    doc["formulas"][0]["expr"] = ["at", "z"]
    doc["formulas"].append(
        dict(
            id="definition",
            kind="constraint",
            meaning="reported objective",
            expr=["eq", 0, ["at", "z"]],
        )
    )
    return doc


class NativeKernelTests(unittest.TestCase):
    def test_exact_private_objective_is_reversible(self):
        for invert in [False, True]:
            with self.subTest(invert=invert):
                doc = graph()
                if invert:
                    equation = doc["formulas"][-1]["expr"]
                    equation[1:] = reversed(equation[1:])
                frozen = deepcopy(doc)
                reduced, binding = native_kernel.extract_objective_graph(doc)
                self.assertEqual(
                    binding, {"objective_var": "z", "defining_row": "definition"}
                )
                self.assertEqual(reduced, example())
                self.assertEqual(doc, frozen)

    def test_other_objective_uses(self):
        for case in ["bound", "cycle", "other-row", "indexed", "observed", "input"]:
            with self.subTest(case=case):
                doc = graph()
                row = doc["formulas"][-1]["expr"]
                if case == "bound":
                    row[0] = "le"
                elif case == "cycle":
                    row[1] = ["add", ["at", "z"], 1]
                elif case == "other-row":
                    doc["formulas"][1]["expr"] = ["ge", ["at", "z"], 0]
                elif case == "indexed":
                    doc["symbols"][-1]["axes"] = ["node"]
                elif case == "input":
                    doc["symbols"][-1]["kind"] = "input"
                else:
                    doc["symbols"][-1]["meaning"] = doc["symbols"][0]["meaning"]
                    with self.assertRaises(ValueError):
                        native_kernel.render("P0274", doc)
                    continue
                self.assertIsNone(native_kernel.extract_objective_graph(doc)[1])

    def test_renaming_axes_and_symbols(self):
        doc = example()
        expected = native_kernel.compile_rows("P0274", doc)
        renamed = {old: "a" + str(i) for i, old in enumerate(doc["axes"])}
        doc["axes"] = {renamed[old]: meaning for old, meaning in doc["axes"].items()}
        for i, symbol in enumerate(reversed(doc["symbols"])):
            symbol["id"] = "local" + str(i)
            symbol["axes"] = [renamed[axis] for axis in symbol["axes"]]
        self.assertEqual(native_kernel.compile_rows("P0274", doc), expected)

    def test_domain_conditions_preserve_scope_and_branch(self):
        denominator = ["at", "den", "i"]
        conditional = [
            "all",
            "i",
            "I",
            ["implies", ["gt", denominator, 0], ["lt", ["div", 1, denominator], 4]],
        ]
        expected = [
            [
                "all",
                "i",
                "I",
                ["implies", ["gt", denominator, 0], ["not", ["eq", denominator, 0]]],
            ]
        ]
        self.assertEqual(native_kernel.domain_conditions(conditional), expected)
        self.assertEqual(
            native_kernel.domain_conditions(["sqrt", ["at", "x"]]),
            [["ge", ["at", "x"], 0]],
        )
        with self.assertRaises(ValueError):
            native_kernel.domain_conditions(["div", 1, 0])

    def test_absolute_label_needs_a_coordinate_lemma(self):
        doc = example()
        doc["formulas"][0]["expr"] = ["sum", "i", "node", ["indexValue", "i"]]
        with self.assertRaisesRegex(ValueError, "absolute label"):
            native_kernel.compile_rows("P0274", doc)

    def test_parent_subset_preserves_its_group(self):
        axes = {"G": "groups", "I": "regions"}
        relation = {("groups", "regions"): "belongs"}
        for op, expected in [
            ("sumIn", ["sum", "r", "I", ["ifProp", ["at", "belongs", "g", "r"], 1, 0]]),
            (
                "allIn",
                ["all", "r", "I", ["implies", ["at", "belongs", "g", "r"], ["true"]]],
            ),
            (
                "someIn",
                ["some", "r", "I", ["and", ["at", "belongs", "g", "r"], ["true"]]],
            ),
        ]:
            body = 1 if op == "sumIn" else ["true"]
            original = ["all", "g", "G", [op, "r", "I", "g", body]]
            self.assertEqual(
                native_kernel.expand_memberships(original, axes, relation),
                ["all", "g", "G", expected],
            )
        with self.assertRaisesRegex(ValueError, "parent"):
            native_kernel.expand_memberships(
                ["someIn", "r", "I", "absent", ["true"]], axes, relation
            )

    def test_set_members_can_be_infinite(self):
        doc = example("P0074")
        doc["formulas"][1]["expr"] = ["some", "v", "portfolios", ["true"]]
        result = native_kernel.compile_rows("P0074", doc)
        self.assertIn("{v // d.allowed v}", result["constraint"][0])
        for tree in (["size", "portfolios"], ["sum", "v", "targets", 1]):
            doc["formulas"][0]["expr"] = tree
            with self.assertRaisesRegex(ValueError, "finite axis|ordinary quantifiers"):
                native_kernel.compile_rows("P0074", doc)

    def test_wrong_coordinates_fail_closed(self):
        for case in ["transposed", "missing", "meaning"]:
            with self.subTest(case=case):
                doc = example()
                if case == "missing":
                    doc["symbols"].pop()
                elif case == "transposed":
                    doc["symbols"][0]["axes"] = list(
                        reversed(doc["symbols"][0]["axes"])
                    )
                else:
                    doc["symbols"][0]["meaning"] = "unknown"
                with self.assertRaises(ValueError):
                    native_kernel.compile_rows("P0274", doc)

    @unittest.skipUnless(os.getenv("LEAN_BIN"), "set LEAN_BIN for the host kernel test")
    def test_host_checks_actual_domain_witness(self):
        doc = graph()
        problem = judge.problem_folders()["P0274"]
        result = native_kernel.check("P0274", doc, problem, os.environ["LEAN_BIN"])
        self.assertEqual(result["whole"], "not-graded")
        self.assertIn(result["stage"], ("input-diagnostic", "coordinate-diagnostic"))
        self.assertEqual(result["certificate"]["objective_graph"]["objective_var"], "z")


if __name__ == "__main__":
    unittest.main()
