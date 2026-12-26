import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option maxRecDepth 6500
set_option maxHeartbeats 2500000
noncomputable section
open WholeReference
open scoped BigOperators
open Classical
attribute [local instance] Classical.propDecidable

namespace TrialP0059
/- The reference requires a normalized lottery on *every* input
   history. In particular a zero clock is still tested, even though
   event epochs are almost surely strictly increasing. Use R26's idle
   action kernel on positive clock records and its zero extension on
   invalid timestamps. This is a public-interface distinction only. -/
abbrev par : GParam := ⟨1⟩
def d : GInput par := ⟨fun _ => 2,fun _ => 1,fun _ _ => 1⟩
theorem admitted : (model par).accepts d :=
  ⟨by decide,fun _ => ⟨by norm_num [d],zero_lt_one⟩,fun _ _ => rfl⟩
abbrev Record (n : Nat) :=
  (Fin n → ℝ × ((I par × Bool) × (Count par × Action par))) ×
  (ℝ × ((I par × Bool) × Count par))
def running {n : Nat} (h : Record n) := 0 < h.2.1 ∧ ∀ j, 0 < (h.1 j).1
def idle (n : Nat) (h : Record n) (b : Action par) : ℝ :=
  if running h then (if b = 0 then 1 else 0) else 0

theorem clockMeasurable {n : Nat} (E : (Record n → Prop) → Prop)
    (full : E (fun _ => True))
    (compl : ∀ S, E S → E (fun h => ¬S h))
    (countable : ∀ S : Nat → Record n → Prop, (∀ k, E (S k)) → E (fun h => ∃ k, S k h))
    (now : ∀ u, E (fun h => h.2.1 < u))
    (before : ∀ j u, E (fun h => (h.1 j).1 < u))
    (b : Action par) (u : ℝ) : E (fun h => idle n h b < u) := by
  letI M : MeasurableSpace (Record n) := {
    MeasurableSet' := E
    measurableSet_empty := by
      convert compl _ full using 1
      funext h
      simp
      exact Set.not_mem_empty h
    measurableSet_compl := compl
    measurableSet_iUnion := by
      intro S hS
      convert countable S hS using 1
      funext h
      exact propext Set.mem_iUnion
  }
  have a : Measurable (fun h : Record n => h.2.1) := measurable_of_Iio now
  have c (j : Fin n) : Measurable (fun h : Record n => (h.1 j).1) := measurable_of_Iio (before j)
  have event : MeasurableSet {h : Record n | running h} := by
    simp only [running,Set.setOf_and,Set.setOf_forall]
    exact (measurableSet_lt measurable_const a).inter (MeasurableSet.iInter fun j =>
      measurableSet_lt measurable_const (c j))
  have mass : Measurable (fun h : Record n => idle n h b) :=
    Measurable.ite event measurable_const measurable_const
  exact mass (measurableSet_Iio (a:=u))

theorem offered : (submitted par).feasible d idle := by
  constructor
  · intro n h
    constructor
    · intro b
      constructor
      · unfold idle
        split_ifs <;> norm_num
      · intro invalid
        unfold idle
        split
        · next hr =>
          split
          · next hb =>
            subst b
            exfalso
            apply invalid
            refine ⟨⟨hr.1,fun j => ⟨hr.2 j,?_⟩⟩,?_,?_⟩
            · intro i k hlt
              exact (ne_of_lt hlt (Subsingleton.elim _ _)).elim
            · intro i k _
              rfl
            · intro i
              simp
          · rfl
        · rfl
    · intro hgood
      have r : running h := ⟨hgood.1,fun j => (hgood.2 j).1⟩
      simp [idle,r,tsum_ite_eq]
  · intro n E h b u
    exact clockMeasurable E h.1.1 h.1.2.1 h.1.2.2 h.2.1 (fun j => (h.2.2.2 j).1) b u

theorem separate : ¬ PlanGraph.Equivalent (model par) (submitted par) := by
  refine PlanGraph.candOnly d idle admitted offered ?_
  rintro ⟨y,hy,h,_⟩
  let w : Path par := fun _ => ((0,(0,true)),0)
  have norm := (hy.2.2.1 0 w).2.2
  change y.policy = (submitted par).observe d idle at h
  rw [h] at norm
  simp [submitted,idle,running,w] at norm
end TrialP0059
end
