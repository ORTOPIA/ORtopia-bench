"""Compare guarded assignment rows on finite sets, including empty sets."""

IMPORTS = ("Mathlib.Algebra.BigOperators.Fin", "Mathlib.Algebra.Order.BigOperators.Group.Finset",
           "Mathlib.Data.Real.Basic")


def applicable(reference, compiled):
    rows = compiled.get("feasible", "")
    return "∑" in reference and "∑" in rows and "then 1 else 0" in reference and "Nat" in reference


def source(reference, compiled):
    return """
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open scoped BigOperators

private theorem gatedAssignment {n : ℕ} (f : Fin n → ℕ) (p : Prop) [Decidable p] :
    ((∀ i, f i = 0 ∨ f i = 1) ∧ (∑ i, f i) = if p then 1 else 0) ↔
    ((∀ i, f i ≤ 1) ∧ (p → (∑ i, f i) = 1) ∧ (∀ i, ¬ p → f i = 0)) := by
  constructor
  · rintro ⟨binary, count⟩
    refine ⟨fun i => ?_, fun hp => ?_, fun i hn => ?_⟩
    · have := binary i
      omega
    · simpa [hp] using count
    · have lower : f i ≤ ∑ j, f j :=
        Finset.single_le_sum (f := f) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      rw [count, if_neg hn] at lower
      omega
  · rintro ⟨bounds, yes, no⟩
    refine ⟨fun i => ?_, ?_⟩
    · have := bounds i
      omega
    · by_cases h : p
      · simpa [h] using yes h
      · rw [if_neg h]
        exact Finset.sum_eq_zero (fun i _ => no i h)

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 450000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    all_goals
      intro d hd x hx
      refine ⟨x, ?_, rfl, ?_⟩
      · simpa only [gold, submitted, WholeReference.model, gatedAssignment, forall_and] using hx
      · simp only [gold, submitted, WholeReference.model, div_one]
  | exact .unknown
end
#print axioms finding
#reduce finding.status
"""
