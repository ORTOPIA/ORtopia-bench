import json
import os
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from whole import basis, general_terms as ast


class WholeModelTerms(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.folders = basis.rows.problem_dirs()
        cls.pid = "P0450"
        cls.public = ast.contract(cls.pid, cls.folders[cls.pid])
        cls.example = json.loads((Path(__file__).parent / "examples/P0450.json").read_text("utf8"))

    def formulas(self):
        doc = self.example.copy()
        accepts = doc.pop("accepts")
        feasible = doc.pop("feasible")
        value = doc.pop("value")
        self.assertEqual(accepts[0], "and")
        meanings = [
            "Positive leg count",
            "Positive product count",
            "Nonnegative arrival probability",
            "Arrival probability at most one",
            "Offer-choice probabilities are admissible",
        ]
        self.assertEqual(len(meanings), len(accepts) - 1)
        doc["formulas"] = [
            {"kind": "input", "meaning": meaning, "expr": part}
            for meaning, part in zip(meanings, accepts[1:])
        ]
        doc["formulas"] += [
            {
                "kind": "constraint",
                "meaning": "Bellman upper bound for every stock and offer",
                "expr": feasible,
            },
            {"kind": "objective", "meaning": "Value at initial stock", "expr": value},
        ]
        return doc

    def test_206_contracts_and_allowed_coordinate_families(self):
        self.assertEqual(len(self.folders), 206)
        for pid, folder in self.folders.items():
            with self.subTest(problem=pid):
                c = ast.contract(pid, folder)
                self.assertEqual(set(c["roots"]), {"parameter", "input", "plan", "value"})
                self.assertNotIn("Contract.Form", c["structures"])
                self.assertNotIn("Pilot.Finding", c["variants"])
                self.assertTrue(all(v["owner"] in c["structures"] for v in c["fields"].values()))
        transit = ast.contract("P0495", self.folders["P0495"])
        self.assertIn("TransitReplay.EventKind.enter", transit["constructors"])
        mine = ast.contract("P0215", self.folders["P0215"])
        self.assertTrue(mine["fields"]["WholeReference.Plan.route"]["type"].endswith("ℝ"))
        self.assertIn(
            "WholeReference.Event.pickup",
            ast.contract("P0278", self.folders["P0278"])["constructors"],
        )

    def test_formula_sections_and_split_input_compile_identically(self):
        terms = ast.compile_model(self.example, self.public)
        self.assertEqual(ast.compile_model(self.formulas(), self.public), terms)
        merged = self.formulas()
        merged["formulas"] = [
            {
                "kind": "input",
                "meaning": "All data are admissible",
                "expr": self.example["accepts"],
            },
            *merged["formulas"][-2:],
        ]
        self.assertEqual(ast.compile_model(merged, self.public), terms)
        objective_only = merged.copy()
        objective_only["formulas"] = [merged["formulas"][-1]]
        self.assertEqual(ast.compile_model(objective_only, self.public)["feasible"], "(True)")

    def test_actual_observation_positions_and_masks(self):
        for pid in basis.pilot.REFERENCE_IDS:
            public = ast.contract(pid, self.folders[pid])
            observation = public["observation"]
            self.assertEqual(
                observation["source_sha256"], basis.pilot.grade.reference_pins(pid)["Contract.lean"]
            )
            self.assertEqual(
                observation["decision_type"], ["coordType", "Contract.Decision", ["parameter"]]
            )
            for part in observation["components"]:
                self.assertIn(part["decision_coordinate"], public["fields"])
                self.assertTrue(part["aliases"])
            ast.Compiler(public, {}).expr(observation["observe_from_decision"], {}, set(ast.ROOTS))
        groups = ast.contract("P0427", self.folders["P0427"])["observation"]["components"]
        self.assertEqual(
            [part["path"] for part in groups], [["fst"], ["snd", "fst"], ["snd", "snd"]]
        )
        self.assertEqual(
            groups[1]["mask"],
            {"coordinate": "Contract.Data.member", "axes": [0, 1], "otherwise": 0},
        )
        masked = ast.contract("P0007", self.folders["P0007"])["observation"]["components"]
        self.assertEqual(masked[0]["mask"]["coordinate"], "Contract.Data.allowed")
        portfolio = ast.contract("P0074", self.folders["P0074"])["observation"]["components"]
        self.assertEqual([part["decision_field"] for part in portfolio], ["a", "b"])
        self.assertEqual(
            self.public["observation"]["coordinates"],
            ["WholeReference.Plan.offset", "WholeReference.Plan.marginal"],
        )

    def test_malformed_formula_protocol(self):
        original = self.formulas()
        for bad in (
            [],
            [{"kind": "input", "meaning": "Rule", "expr": 0}],
            [{"kind": "objective", "meaning": " ", "expr": 0}],
            [*original["formulas"], original["formulas"][-1]],
            [
                {"kind": "objective", "meaning": "x", "expr": 1, "id": "q"},
                {"kind": "input", "meaning": "y", "expr": ["true"], "id": "q"},
            ],
        ):
            with self.subTest(bad=bad), self.assertRaises(ast.Invalid):
                ast.compile_model({**original, "formulas": bad}, self.public)
        with self.assertRaises(ast.Invalid):
            ast.compile_model({**self.example, "formulas": original["formulas"]}, self.public)

    def test_checked_bindings_and_safe_generated_names(self):
        drone = ast.contract("P0039", self.folders["P0039"])
        chinese = ast.Compiler(drone, {"α": {"meaning": "需求系数"}})
        self.assertEqual(chinese.mapping["α"], "WholeReference.Data.demandScale")
        c = ast.Compiler(self.public, {"periods": {"meaning": "EXTRA periods"}})
        self.assertEqual(c.mapping["periods"], "WholeReference.Parameter.extraPeriods")
        with self.assertRaises(ast.Unaligned) as ex:
            ast.Compiler(self.public, {"x": {"meaning": "unrecognized input"}})
        self.assertEqual(ex.exception.local_key, "x")
        with self.assertRaises(ast.Unaligned):
            ast.Compiler(
                self.public,
                {"x": {"coordinate": "WholeReference.Parameter.legs", "meaning": "products"}},
            )
        injected = "unexpected )\naxiom fake : False"
        generated = c.expr(["forall", injected, "Nat", ["eq", ["var", injected], 0]], {}, set())
        self.assertNotIn("axiom", generated)
        for bad in (
            ["app", "WholeReference.model", 0],
            ["field", ["input"], "WholeReference.rows"],
            ["constructor", "Pilot.Finding.equivalent", ["unit"]],
            ["div", 1, 0],
            ["var", "free"],
        ):
            with self.subTest(bad=bad), self.assertRaises(ast.Invalid):
                c.expr(bad, {}, {"parameter", "input", "raw"})
        with self.assertRaises(ast.Invalid):
            ast.compile_model({**self.example, "accepts": ["raw"]}, self.public)

    def test_parameter_only_sense_and_auxiliary_types(self):
        p = ast.contract("P0448", self.folders["P0448"])
        c = ast.Compiler(p, {})
        term = c.sense(
            ["if", ["field", ["parameter"], "WholeReference.Parameter.primal"], "max", "min"]
        )
        self.assertIn("ModelJudge.Sense.max", term)
        with self.assertRaises(ast.Invalid):
            c.sense(["if", ["input"], "max", "min"])
        aux = {**self.example, "raw_type": ["pairType", "Plan", "Nat"], "observe": ["fst", ["raw"]]}
        self.assertIn("Prod.fst", ast.compile_model(aux, self.public)["observe"])

    @unittest.skipUnless(os.environ.get("LEAN_BIN"), "requires Lean 4.8 and compiled mathlib")
    def test_public_observations_equal_the_pinned_coordinate_projection(self):
        executable = os.environ["LEAN_BIN"]
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            basis.compile_module(executable, work, basis.LEAN / "lean_equivalence/ModelJudge.lean")
            basis.compile_module(executable, work, basis.LEAN / "evaluation/Pilot.lean")
            for pid in sorted(basis.pilot.REFERENCE_IDS):
                with self.subTest(problem=pid):
                    public = ast.contract(pid, self.folders[pid])
                    term = public["observation"]["observe_from_decision"]
                    expr = ast.Compiler(public, {}).expr(term, {}, set(ast.ROOTS))
                    lean = basis.with_mathlib(executable) if pid == "P0411" else executable
                    basis.compile_module(
                        lean, work, basis.LEAN / "evaluation" / pid / "Contract.lean"
                    )
                    source = f"""import Contract
set_option linter.unusedVariables false
def publicView (p : Contract.Parameter) (d : Contract.Data p) (x : Contract.Decision p) :
    Contract.Plan p := {expr}
theorem checkedProjection (p : Contract.Parameter) (m : Contract.Form p)
    (d : Contract.Data p) (x : Contract.Decision p) :
    publicView p d x = (Contract.asModel p m).observe d x := rfl
#print axioms checkedProjection
"""
                    out = basis.rows.run_lean(lean, work, ["--stdin"], source)
                    basis.rows.audit(out, ["checkedProjection"])

    @unittest.skipUnless(os.environ.get("LEAN_BIN"), "requires Lean 4.8 and compiled mathlib")
    def test_split_p0450_has_a_universal_kernel_certificate(self):
        from whole import general_kernel

        model = ast.compile_model(self.formulas(), self.public)
        result = general_kernel.verify(self.pid, model, os.environ["LEAN_BIN"])
        self.assertEqual(result["whole"], "equivalent", result)


if __name__ == "__main__":
    unittest.main()
