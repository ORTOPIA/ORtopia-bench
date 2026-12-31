"""Regression tests for the proposal stage. Lean still decides witness validity."""
import unittest

from whole import solver_inputs


def example(params, fields, accepts):
    return f"""namespace WholeReference
{params}
structure Input (p : Parameter) where
{fields}
def model (p : Parameter) where
  accepts := {accepts}
  feasible := fun _ _ => True
end WholeReference
"""


class SolverInputsTest(unittest.TestCase):
    def test_bounded_and_independent_of_identifier(self):
        ref = example(
            "structure Parameter where\n  count : Nat\n  State : Type",
            "  discount : ℝ\n  below : ℝ\n  above : ℝ\n  update : ((p.State → ℝ) → (Nat → p.State))",
            "fun d => p.count > 0 ∧ 0 < d.discount ∧ d.discount < 1 ∧ d.below < d.above",
        )
        proposals = solver_inputs.candidates(ref)
        self.assertEqual(("⟨1, Unit⟩", "⟨(1 / 2), 0, 1, (fun _ _ => ())⟩"), proposals[0])
        self.assertLessEqual(len(proposals), 4)
        self.assertEqual(len(set(proposals)), len(proposals))
        self.assertEqual(proposals, solver_inputs.candidates(ref, "arbitrary"))

    def test_finite_index_and_distinct_branches(self):
        ref = example(
            "structure Parameter where\n  n : Nat\nabbrev I (p : Parameter) := Fin p.n",
            "  start : I p\n  finish : I p\n  rate : Bool → ℝ",
            "fun d => d.start < d.finish ∧ d.rate false < d.rate true",
        )
        p, d = solver_inputs.candidates(ref)[0]
        self.assertEqual(p, "⟨2⟩")
        self.assertEqual(d, "⟨⟨0, by decide⟩, ⟨1, by decide⟩, (fun b => if b then 1 else 0)⟩")

    def test_helper_and_alias(self):
        ref = example(
            "abbrev Parameter := Unit\nabbrev Vec (n : Nat) := Fin n → ℝ",
            "  vec : Vec 2\n  rate : ℝ",
            "positive p",
        )
        ref = ref.replace("def model", """def positive (p : Parameter) (d : Input p) : Prop := by
  classical
  exact ((d.rate) > (0 : ℝ))
def model""")
        self.assertEqual(solver_inputs.candidates(ref)[0], ("()", "⟨(fun _ => 0), 1⟩"))

    def test_unsupported_fields_and_empty_codomain(self):
        for t in ("SomeUnsupportedType", "Fin 0"):
            ref = example("abbrev Parameter := Nat", "  opaqueData : " + t, "fun _ => True")
            self.assertEqual(solver_inputs.candidates(ref), [])

    def test_external_empty_index_needs_a_trivial_domain(self):
        ref = """structure Parameter where
  n : Nat
  m : Nat
abbrev Input (p : Parameter) := External.Table p.n p.m
def model (p : Parameter) where
  accepts := fun _ => True
  feasible := fun _ _ => True
"""
        self.assertEqual(solver_inputs.candidates(ref),
                         [("⟨0, 0⟩", "(by constructor <;> exact fun i => Fin.elim0 i)")])
        self.assertFalse(solver_inputs.candidates(ref.replace("=> True", "=> False")))

    def test_affine_hints_exclude_guarded_comparisons(self):
        ref = example(
            "structure Parameter where\n  n : Nat",
            "  x : ℝ\n  y : ℝ\n  m : Fin p.n → Fin p.n → ℝ",
            "fun d => p.n > 0 ∧ d.x + d.y = 1 ∧ (∀ i, 0 < d.m i i) ∧ "
            "(∀ i j, i ≠ j → d.m i j ≤ 0)",
        )
        self.assertEqual(solver_inputs.candidates(ref)[0], ("⟨1⟩", "⟨0, 1, (fun _ _ => 1)⟩"))

    def test_recurrences_do_not_depend_on_field_names(self):
        ref = example(
            "abbrev Parameter := Unit",
            "  a : Nat → (Nat → ℝ) → ℝ\n  b : ℝ → (Nat → ℝ → ℝ) → Nat → ℝ",
            "fun _ => True",
        )
        _, d = solver_inputs.candidates(ref)[0]
        self.assertEqual(d.count("Nat.rec"), 2)

    def test_sum_and_nullary_constructor_need_no_source_names(self):
        ref = example(
            "structure Parameter where\n  n : Nat\n"
            "abbrev Index (p : Parameter) := Sum (Fin p.n) (Fin p.n)\n"
            "inductive Kind where\n  | first | second",
            "  origin : Index p\n  kind : Kind",
            "fun _ => True",
        )
        p, d = solver_inputs.candidates(ref)[0]
        self.assertEqual(p, "⟨1⟩")
        self.assertEqual(d, "⟨Sum.inl ⟨0, by decide⟩, (by constructor)⟩")

    def test_strictly_increasing_table(self):
        ref = example(
            "abbrev Parameter := Unit",
            "  weight : Fin 6 → ℝ",
            "fun d => 0 < d.weight 0 ∧ ∀ i j, i < j → d.weight i < d.weight j",
        )
        first, *_, last = solver_inputs.candidates(ref)
        self.assertIn("fun _ => 1", first[1])
        self.assertIn("fun i => (i.val : ℝ) + 1", last[1])

    def test_does_not_copy_source_into_terms(self):
        ref = example(
            "abbrev Parameter := Nat",
            "  untrustedName : ℝ -- sorry\n  fact : Nat → Prop",
            "fun d => d.untrustedName ≥ 0",
        )
        proposals = solver_inputs.candidates(ref)
        self.assertTrue(proposals)
        for p, d in proposals:
            self.assertNotIn("sorry", d)
            self.assertNotIn("untrustedName", d)
            self.assertTrue(p.isdigit())


if __name__ == "__main__":
    unittest.main()
