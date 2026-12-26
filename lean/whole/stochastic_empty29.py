"""Diagnostic lemma for the P0019 no-driver branch only.

The transfer targets the submitted raw pair of policy and count processes.
Append HELPERS after defining gold and submitted. This does not declare a
whole-model verdict, and the hypothesis on the driver count is essential.
"""

HELPERS = """
open scoped BigOperators
namespace StochasticEmpty

-- These facts concern the index and action types alone.
theorem noDriver {p : GParam} (h : p.drivers = 0) (i : WholeReference.I p) : False :=
  Nat.not_lt_zero _ (by simpa only [h] using i.isLt)

theorem onlyNone {p : GParam} (h : p.drivers = 0) (a : Option (WholeReference.I p)) :
    a = none := by
  cases a with
  | none => rfl
  | some i => exact (noDriver h i).elim

theorem sumEmpty {p : GParam} (h : p.drivers = 0) (f : WholeReference.I p → ℝ) :
    (∑ i, f i) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  exact (noDriver h i).elim

-- This transfer targets the pair of policy and count processes in P0019.
theorem emptyDrivers (p : GParam) (h : p.drivers = 0) :
    PlanGraph.Equivalent (gold p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d _ x _
    refine ⟨(x.policy, fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ _ => 0), ?_, rfl, ?_⟩
    · refine ⟨fun _ _ _ _ => onlyNone h _, fun i => (noDriver h i).elim,
        fun i => (noDriver h i).elim, fun i => (noDriver h i).elim,
        fun i => (noDriver h i).elim, ?_, fun _ _ i => (noDriver h i).elim⟩
      intro j k a b ha
      exact ⟨fun _ => True, ha.1.1, fun ω _ =>
        iff_of_true trivial ((onlyNone h (x.policy.recommendation j k ω)).trans (onlyNone h b).symm)⟩
    · funext ω
      simp only [submitted, gold, WholeReference.model, sumEmpty h]
  · intro d _ y _
    refine ⟨⟨y.1, fun _ _ _ => 0, fun _ _ _ _ => 0,
      fun _ _ _ => 0, fun _ _ _ _ => 0⟩, ?_, rfl, ?_⟩
    · refine ⟨⟨fun i => (noDriver h i).elim, fun i => (noDriver h i).elim,
        fun i => (noDriver h i).elim⟩, ?_⟩
      intro j k
      refine ⟨?_, fun _ => ⟨fun _ => onlyNone h _, fun _ i => (noDriver h i).elim⟩⟩
      have constant : y.1.recommendation j k = fun _ => none := funext (fun _ => onlyNone h _)
      dsimp only
      rw [constant]
      exact measurable_const
    · funext ω
      simp only [submitted, gold, WholeReference.model, sumEmpty h]

end StochasticEmpty
"""
