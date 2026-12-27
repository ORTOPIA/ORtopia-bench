noncomputable section
namespace TrialP0047
open WholeReference Classical
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
theorem noReplacement :
    (model p).accepts d ∧ (∃ z, (model p).feasible d z) ∧
      ¬ ∃ z, (submitted p).feasible d z := by
  refine ⟨admitted,⟨x,deliveredPlan⟩,?_⟩
  rintro ⟨y,hy⟩
  let u := (submitted p).observe d y
  have row : ∀ i : C p, (∑ k : K p, ∑ j : N p,
        if d.arc (.inr i) j = true ∧ u.takes (.inr i) j k = true then (1:ℝ) else 0) = 1 := by
    first | exact hy.2.1 | ortopia_from hy
  have forced : ∀ a b : Fin 3, (∀ j, arc (c a false) j = true → j = c b false) →
      u.takes (c a false) (c b false) 0 = true := by
    intro a b onlyArc
    have one := row (a,false)
    change (∑ k : Fin 1, ∑ j : node,
      if arc (c a false) j = true ∧ u.takes (c a false) j k = true then (1:ℝ) else 0) = 1 at one
    rw [Fin.sum_univ_one, Finset.sum_eq_single (c b false)] at one
    · by_contra bad
      simp [bad] at one
    · intro j _ hj
      exact if_neg (fun h => hj (onlyArc j h.1))
    · simp
  exact observableGap.2.2 ⟨y,hy,forced 1 2 (by decide),forced 2 1 (by decide)⟩
end TrialP0047
end
#print axioms TrialP0047.noReplacement
