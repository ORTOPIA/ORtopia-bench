import copy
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
        return copy.deepcopy(self.example)

    def test_250_contracts_and_allowed_coordinate_families(self):
        self.assertEqual(len(self.folders), 250)
        for pid, folder in self.folders.items():
            with self.subTest(problem=pid):
                c = ast.contract(pid, folder)
                self.assertEqual(set(c["roots"]), {"parameter", "input", "plan", "value"})
                for key, field in c["fields"].items():
                    mapped = ast.Compiler(c, {"local": {"meaning": field["meaning"]}})
                    self.assertEqual(mapped.mapping, {"local": key})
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

    def test_english_examples_preserve_legacy_field_bindings(self):
        for path in sorted((Path(__file__).parent / "examples").glob("*.json")):
            with self.subTest(problem=path.stem):
                example = json.loads(path.read_bytes())
                self.assertNotRegex(json.dumps(example, ensure_ascii=False), r"[\u3400-\u9fff]")
                schema = ast.contract(path.stem, self.folders[path.stem])
                compiled = ast.compile_model(example, schema)
                original = ast.meanings.legacy_catalogue()[path.stem]
                keys = ast.Compiler(schema, example["bindings"]).mapping
                for name, key in keys.items():
                    self.assertEqual(example["bindings"][name]["meaning"], schema["fields"][key]["meaning"])
                    example["bindings"][name]["meaning"] = original[key]
                self.assertEqual(ast.compile_model(example, schema), compiled)

    def test_formula_sections_and_split_input_compile_identically(self):
        terms = ast.compile_model(self.example, self.public)
        renamed = self.formulas()
        renamed["formulas"][-1]["meaning"] = "期初库存下的总估值"
        self.assertEqual(ast.compile_model(renamed, self.public), terms)
        merged = self.formulas()
        merged["formulas"] = [
            {
                "kind": "input",
                "meaning": "全部输入条件成立",
                "expr": ["and", *[row["expr"] for row in merged["formulas"] if row["kind"] == "input"]],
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
            [{"kind": "input", "meaning": "规则", "expr": 0}],
            [{"kind": "objective", "meaning": " ", "expr": 0}],
            [*original["formulas"], original["formulas"][-1]],
            [
                {"kind": "objective", "meaning": "常数", "expr": 1, "id": "q"},
                {"kind": "input", "meaning": "条件", "expr": ["true"], "id": "q"},
            ],
        ):
            with self.subTest(bad=bad), self.assertRaises(ast.Invalid):
                ast.compile_model({**original, "formulas": bad}, self.public)
        with self.assertRaises(ast.Invalid):
            ast.compile_model({**self.example, "accepts": ["true"]}, self.public)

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
            bad_input = self.formulas()
            bad_input["formulas"][0]["expr"] = ["raw"]
            ast.compile_model(bad_input, self.public)

    def test_bool_indexed_plan_coordinates(self):
        public = ast.contract("P0471", self.folders["P0471"])
        view = public["observation"]
        self.assertEqual(view["kind"], "boolPlanCases")
        one, two = view["cases"]
        self.assertIs(one["parameter"], False)
        self.assertIs(two["parameter"], True)
        self.assertEqual([part["path"] for part in one["components"]], [[]])
        self.assertEqual([part["path"] for part in two["components"]], [["fst"], ["snd"]])
        keys = ["WholeReference.Contract." + k for k in ("amount", "rebate", "transfer")]
        for component in [*one["components"], *two["components"]]:
            self.assertEqual(component["record"], "WholeReference.Contract")
            self.assertEqual(component["coordinates"], keys)
        item = {
            "version": "whole-model-1", "sense": "max", "observe": ["raw"],
            "axes": {"a": "单份合同", "b": "双份合同"},
            "roots": {"parameter": "合同比较类别", "raw": "完整方案"},
            "bindings": {name: {"meaning": public["fields"][key]["meaning"]}
                         for name, key in zip(("x", "y", "z"), keys, strict=True)},
            "formulas": [{
                "kind": "objective", "meaning": "字段投影接口样例",
                "expr": [
                    "boolPlanCases", "Real", ["raw"],
                    "a", ["field", ["var", "a"], "x"],
                    "b", ["add", ["field", ["fst", ["var", "b"]], "y"],
                          ["field", ["snd", ["var", "b"]], "z"]],
                ],
            }],
        }
        term = ast.compile_model(item, public)
        self.assertEqual(term["observe"], "x")
        for needle in ["Bool.casesOn", "Prod.fst", "Prod.snd", *keys]:
            self.assertIn(needle, term["value"])
        for root in ("raw", "parameter"):
            malformed = copy.deepcopy(item)
            del malformed["roots"][root]
            with self.assertRaises(ast.Invalid):
                ast.compile_model(malformed, public)
        # A binder in the first branch must not be usable in the other one.
        malformed = copy.deepcopy(item)
        malformed["formulas"][0]["expr"][-1] = ["var", "a"]
        with self.assertRaisesRegex(ast.Invalid, "Unbound"):
            ast.compile_model(malformed, public)
        probe = item["formulas"][0]["expr"]
        with self.assertRaises(ast.Invalid):
            ast.Compiler(self.public, {}).expr(probe, {}, set(ast.ROOTS))
        with self.assertRaises(ast.Invalid):
            ast.Compiler(public, {}).expr(probe, {}, {"input", "parameter"})

    @unittest.skipUnless(os.environ.get("LEAN_BIN"), "requires Lean")
    def test_bool_plan_projection_elaborates_and_reduces(self):
        public = ast.contract("P0471", self.folders["P0471"])
        c = ast.Compiler(public, {})
        term = c.expr(
            ["boolPlanCases", "Nat", ["raw"],
             "one", ["field", ["var", "one"], "WholeReference.Contract.amount"],
             "two", ["field", ["snd", ["var", "two"]], "WholeReference.Contract.transfer"]],
            {}, set(ast.ROOTS),
        )
        # A small coordinate-only fixture tests both reductions without mathlib.
        source = f"""namespace WholeReference
structure Contract where
  amount : Nat
  rebate : Nat
  transfer : Nat
abbrev Plan : Bool → Type
  | true => Contract × Contract
  | false => Contract
end WholeReference
abbrev GPlan := WholeReference.Plan
def readCoordinate (p : Bool) (x : GPlan p) : Nat := {term}
example : readCoordinate false ⟨1,2,3⟩ = 1 := rfl
example : readCoordinate true (⟨1,2,3⟩, ⟨4,5,6⟩) = 6 := rfl
"""
        with tempfile.TemporaryDirectory() as tmp:
            basis.rows.run_lean(os.environ["LEAN_BIN"], Path(tmp), ["--stdin"], source)

    def test_incomplete_or_nonrecord_cases_do_not_publish_fields(self):
        header = """namespace WholeReference
abbrev Parameter := Bool
structure Extra where
  hidden : Nat
abbrev Plan : Parameter → Type
  | false => Extra
"""
        for tail in ("", "  | true => privateRule 2", "  | true => Unknown",
                     "  | false => Extra\n  | true => Extra"):
            with self.subTest(tail=tail), tempfile.TemporaryDirectory() as tmp:
                path = Path(tmp) / "WholeReference.lean"
                path.write_text(header + tail + "\nend WholeReference\n", encoding="utf8")
                public = {
                    "roots": {"plan": "WholeReference.Plan p", "parameter": "WholeReference.Parameter"},
                    "type_notation": {}, "fields": {}, "structures": {}, "variants": {},
                    "constructors": {},
                }
                ast._declarations(path, public)
                ast._public_shapes(public)
                self.assertNotIn("plan_cases", public)
                self.assertNotIn("WholeReference.Extra.hidden", public["fields"])

    def test_complex_operators_have_fixed_arity_and_imports(self):
        c = ast.Compiler(self.public, {})
        for op, expr, expected in (
            ("Complex", "Complex", "(Complex)"),
            ("complexMk", ["complexMk", 1, 2], "(Complex.mk (1) (2))"),
            ("complexRe", ["complexRe", ["var", "z"]], "(Complex.re z)"),
            ("complexIm", ["complexIm", ["var", "z"]], "(Complex.im z)"),
        ):
            with self.subTest(op=op):
                c.imports.clear()
                compile_term = c.typ if op == "Complex" else c.expr
                self.assertEqual(compile_term(expr, {"z": "z"}, set()), expected)
                self.assertEqual(c.imports, {"Mathlib.Data.Complex.Basic"})
        for bad in (["complexRe"], ["complexIm", 1, 2], ["complexMk", 1], ["complexMk", 1, 2, 3]):
            with self.subTest(bad=bad), self.assertRaises(ast.Invalid):
                c.expr(bad, {}, set())

    @unittest.skipUnless(os.environ.get("LEAN_BIN"), "requires Lean 4.8 and compiled mathlib")
    def test_complex_construction_and_projections_reduce(self):
        c = ast.Compiler(self.public, {})
        ty = c.typ("Complex", {}, set())

        def expr(t):
            return c.expr(t, {"x": "x", "y": "y", "z": "z"}, set())

        pair = ["complexMk", ["var", "x"], ["var", "y"]]
        re = expr(["complexRe", pair])
        im = expr(["complexIm", pair])
        z = ["var", "z"]
        both = expr(["complexMk", ["complexRe", z], ["complexIm", z]])
        source = "\n".join("import " + m for m in sorted(c.imports)) + f"""
set_option autoImplicit false
example (x y : ℝ) : {re} = x := rfl
example (x y : ℝ) : {im} = y := rfl
example (z : {ty}) : {both} = z := rfl
"""
        with tempfile.TemporaryDirectory() as tmp:
            lean = basis.with_mathlib(os.environ["LEAN_BIN"])
            basis.rows.run_lean(lean, Path(tmp), ["--stdin"], source)

    def test_measurable_space_requires_matching_public_fields(self):
        for pid, owner, carrier, events in (
            ("P0019", "WholeReference", "Sample", "sigma"),
            ("P0455", "WholeReference", "Outcome", "allEvents"),
            ("P0467", "BrownianQueue", "Outcome", "events"),
            ("P0485", "WorkloadDiffusionScopes", "Sample", "sigma"),
        ):
            public = ast.contract(pid, self.folders[pid])
            names = {"Ω": f"{owner}.Parameter.{carrier}", "σ": f"{owner}.Parameter.{events}"}
            c = ast.Compiler(public, names)
            domain = ["typeField", ["parameter"], "Ω"]
            space = ["field", ["parameter"], "σ"]
            scope = ["withMeasurableSpace", domain, space]
            self.assertIn("letI : MeasurableSpace", c.typ([*scope, ["Measure", domain]], {}, {"parameter"}))
            self.assertIn(names["σ"], c.expr([*scope, ["true"]], {}, {"parameter"}))
            with self.assertRaises(ast.Invalid):
                c.expr([*scope, ["true"]], {}, set())
            for bad in (
                ["withMeasurableSpace", "Real", space, ["true"]],
                ["withMeasurableSpace", domain, ["field", ["input"], "σ"], ["true"]],
                ["withMeasurableSpace", domain, ["field", ["parameter"], "Ω"], ["true"]],
                ["withMeasurableSpace", domain, ["var", "injected"], ["true"]],
                ["integrable", ["lambda", "x", "Real", ["var", "x"]]],
                ["tendstoAtTop", 1], ["measureReal", 1], ["erealTop", 1],
            ):
                with self.subTest(pid=pid, bad=bad), self.assertRaises(ast.Invalid):
                    c.expr(bad, {}, {"input", "parameter"})

    @unittest.skipUnless(os.environ.get("LEAN_BIN"), "requires Lean 4.8 and compiled mathlib")
    def test_analysis_and_probability_operators_compile(self):
        c = ast.Compiler(ast.contract("P0467", self.folders["P0467"]), {})
        one = ["as", "Real", 1]
        ident = ["lambda", "x", "Real", ["var", "x"]]
        mu = ["dirac", one]
        domain = ["typeField", ["parameter"], "BrownianQueue.Parameter.Outcome"]
        events = ["field", ["parameter"], "BrownianQueue.Parameter.events"]
        scope = ["withMeasurableSpace", domain, events]
        cases = [
            ("NNReal", ["realToNNReal", one]),
            ("ENNReal", ["ennrealTop"]),
            ("EReal", ["erealTop"]),
            ("Real", ["ennrealToReal", ["ennrealOfReal", one]]),
            ("Real", ["rpow", ["log", one], one]),
            ("Real", ["sin", ["cos", one]]),
            ("Prop", ["continuous", ident]),
            ("Prop", ["measurable", ident]),
            ("Prop", ["integrable", ident, mu]),
            ("Prop", ["isProbabilityMeasure", ["measureMap", ident, mu]]),
            ("Real", ["measureReal", mu, ["setOf", ["lambda", "x", "Real", ["true"]]]]),
            ("Prop", ["tendstoAtTop", ident, one]),
            ("Prop", [*scope, ["measurable", ["lambda", "s", domain, one]]]),
            ([*scope, ["arrow", ["Measure", domain], "Prop"]],
             [*scope, ["lambda", "m", ["Measure", domain], ["isProbabilityMeasure", ["var", "m"]]]]),
        ]
        checks = []
        for typ, expr in cases:
            ty = c.typ(typ, {}, {"parameter"})
            term = c.expr(expr, {}, {"parameter"})
            checks.append(f"example (p : BrownianQueue.Parameter) : {ty} := {term}")
        source = "\n".join("import " + m for m in sorted(c.imports)) + """
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
structure BrownianQueue.Parameter where
  Outcome : Type
  events : MeasurableSpace Outcome
""" + "\n".join(checks) + "\nend\n"
        with tempfile.TemporaryDirectory() as tmp:
            lean = basis.with_mathlib(os.environ["LEAN_BIN"])
            basis.rows.run_lean(lean, Path(tmp), ["--stdin"], source)

    def test_parameter_only_sense_and_auxiliary_types(self):
        p = ast.contract("P0448", self.folders["P0448"])
        c = ast.Compiler(p, {})
        term = c.sense(
            ["if", ["field", ["parameter"], "WholeReference.Parameter.primal"], "max", "min"]
        )
        self.assertIn("ModelJudge.Sense.max", term)
        with self.assertRaises(ast.Invalid):
            c.sense(["if", ["input"], "max", "min"])
        aux = {**self.example, "roots": {"raw": "扩展方案", "raw.fst": "原方案"}, "raw_type": ["pairType", "Plan", "Nat"], "observe": ["fst", ["raw"]]}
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
