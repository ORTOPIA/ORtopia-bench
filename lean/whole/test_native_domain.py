"""Regressions for exact finite witnesses and source data bindings."""

from copy import deepcopy
from fractions import Fraction
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "evaluation/meaning_pilot"))
from whole import native_domain as domain
from whole import native_projection


class FiniteDomainTest(unittest.TestCase):
    def test_shadowed_binders_keep_their_lexical_depth(self):
        def expr(a, b, c):
            return ["all", a, "I", ["all", b, "I", ["some", c, "I", ["idxEq", b, c]]]]

        axes = {"I": "shops"}
        expected = [
            "all",
            "shops",
            ["all", "shops", ["some", "shops", ["idxEq", 1, 2]]],
        ]
        self.assertEqual(
            native_projection.canonical(
                expr("i", "i", "k"), axes, {}, allow_shadow=True
            ),
            expected,
        )
        self.assertEqual(
            native_projection.canonical(expr("i", "j", "k"), axes, {}), expected
        )
        outer = [
            "all",
            "i",
            "I",
            ["all", "j", "I", ["some", "k", "I", ["idxEq", "i", "k"]]],
        ]
        self.assertNotEqual(
            native_projection.canonical(outer, axes, {}, allow_shadow=True), expected
        )

    def test_subset_parent_is_required(self):
        term = ["all", "p", "parents", ["someIn", "c", "children", "p", ["true"]]]
        self.assertEqual(
            domain.ground(term, {"parents": [1], "children": []}, {}, None),
            ("all", ("some",)),
        )
        with self.assertRaises(ValueError):
            domain.ground(term, {"parents": [1, 2], "children": [0]}, {}, None)

    def test_natural_fraction_is_not_a_boolean(self):
        self.assertNotEqual(domain.lean_term(Fraction(1, 2)), domain.lean_term(True))
        self.assertIn("den", domain.lean_term(("nat", Fraction(1, 2))))

    def test_partial_operations_are_branch_guarded(self):
        zero = Fraction(0)
        div = ("div", Fraction(1), zero)
        self.assertEqual(
            domain.operations_defined(div), ("all", ("not", ("eq", zero, zero)))
        )
        guarded = domain.operations_defined(("ifProp", False, div, zero))
        self.assertIn("(!false)", domain.lean_term(guarded))

    def test_witness_rejects_data_retyping_even_when_unused(self):
        profiles = json.loads(
            (domain.HERE / "native_domain_witnesses.json").read_bytes()
        )
        spec = deepcopy(profiles["P0024"])
        axis = {v: f"a{i}" for i, v in enumerate(spec["axes"])}
        syms = [
            dict(
                id=f"s{i}",
                meaning=m,
                kind="input",
                sort=v["sort"],
                axes=[axis[a] for a in v["axes"]],
            )
            for i, (m, v) in enumerate(spec["values"].items())
        ]
        doc = dict(
            version="formula-meaning-1",
            sense="min",
            axes={v: k for k, v in axis.items()},
            symbols=syms,
            formulas=[
                dict(id="value", kind="objective", meaning="cost", expr=0),
                dict(id="ok", kind="constraint", meaning="feasible", expr=["true"]),
            ],
        )
        entry = next((v for v in spec["values"].values() if v["sort"] == "bool"), None)
        self.assertIsNotNone(entry)
        entry["cells"][next(iter(entry["cells"]))] = 1
        with self.assertRaisesRegex(ValueError, "logical value"):
            domain.render(doc, spec)


if __name__ == "__main__":
    unittest.main()
