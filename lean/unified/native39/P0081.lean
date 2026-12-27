noncomputable section
namespace TrialP0081
open WholeReference Classical
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
-- The station cannot be reached by the closing time. The reference can
-- still serve both requests on the cycle. A cut forces a physical last stop.
def early : GInput par := {d with latest := fun _ => 0}
theorem noReplacement :
    (model par).accepts early ∧ (∃ z, (model par).feasible early z) ∧
      ¬ ∃ z, (submitted par).feasible early z := by
  refine ⟨admitted,⟨x,?_⟩,?_⟩
  · have maxd : Classical.epsilon (fun v : ℝ => (∃ i : R par, v = early.deadline i) ∧
        ∀ i, early.deadline i ≤ v) = 10 := by
      have h : ∃ v : ℝ, (∃ i : R par, v = early.deadline i) ∧ ∀ i, early.deadline i ≤ v :=
        ⟨10,⟨0,rfl⟩,fun _ => le_rfl⟩
      exact (Classical.epsilon_spec h).1.choose_spec
    have h : True := trivial
    dsimp only [model]
    ortopia_open h [served,bit,maxDeadline]
    rw [maxd]
    norm_num [x,early,d,par,send,recv,Fin.sum_univ_one,Fin.sum_univ_two]
  · rintro ⟨y,hy⟩
    let u := (submitted par).observe early y
    have law : ∀ k : K par, ∀ S : R par → Prop, ∀ i : R par, S i →
        (∑ j, if S j then (if u.last k j then (1:ℝ) else 0) else 0) +
          (∑ a : Pair par, if S a.val.1 ∧ ¬ S a.val.2 then (if u.between k a then (1:ℝ) else 0) else 0)
            ≥ (if u.last k i then (1:ℝ) else 0) +
              (∑ a : Pair par, if a.val.1=i then (if u.between k a then (1:ℝ) else 0) else 0) := by
      first | exact hy.2.2.2.2.1 | ortopia_from hy
    have served0 : (∑ k : Fin 1, ((if u.last k 0 then (1:ℝ) else 0) +
        (∑ a : Pair par, if a.val.1=0 then (if u.between k a then (1:ℝ) else 0) else 0))) = 1 := by
      first | exact hy.2.1 0 | ortopia_from hy
    rw [Fin.sum_univ_one] at served0
    have none : ∀ j, u.last 0 j = false := by
      intro j
      by_contra bad
      have last : u.last 0 j = true := Bool.eq_true_of_not_eq_false bad
      have t := (hy.2.2.2.2.2.2.2.2.2.1 0).2 j
      have a := (hy.2.2.2.2.2.2.2.2.2.2.1 0 j).1
      have b := (hy.2.2.2.2.2.2.2.2.2.2.2.2.1 0).2.2.2
      change y.1.last 0 j = true at last
      norm_num [early,d,last] at t a b
      linarith
    have cut := law 0 (fun _ => True) 0 trivial
    rw [served0] at cut
    norm_num [none] at cut
end TrialP0081
end
#print axioms TrialP0081.noReplacement
