import Submission
import PlanGraph
import Mathlib.Tactic.NormNum

namespace WaterPolicy
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4100000
set_option maxRecDepth 13000

open MeasureTheory Set
open scoped Classical
/- Demand is identically zero. A constant measurable flush-and-buy-one
   action is always feasible under this probability law. At a negative
   off-support demand, the candidate forces flush-and-buy-zero instead. -/
abbrev p : Parameter := ()
def d : Input p :=
  ⟨Measure.dirac (fun _ => 0), Measure.dirac 0,1,1,1,1,1,1/2,fun _ => 0,0,0⟩
def x : Plan p := ⟨fun _ _ => (true,1)⟩
theorem legal : (model p).accepts d := by
  change valid d
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp [d]
  · simp [d]
  · simp [d, Measure.dirac_apply]
  · intro t E _
    by_cases h : ∀ j ∈ t, (0:ℝ) ∈ E j
    · have h₁ : d.paths {w | ∀ j ∈ t, w j ∈ E j} = 1 := by
        simp [d,Measure.dirac_apply,Set.indicator,h]
        exact h
      rw [h₁]
      symm
      apply Finset.prod_eq_one
      intro i hi
      simp [d,Measure.dirac_apply,Set.indicator,h i hi]
    · have h₀ : d.paths {w | ∀ j ∈ t, w j ∈ E j} = 0 := by
        simp [d,Measure.dirac_apply,Set.indicator,h]
      rw [h₀]
      push_neg at h
      obtain ⟨i,hi,hv⟩ := h
      symm
      apply Finset.prod_eq_zero hi
      simp [d,Measure.dirac_apply,Set.indicator,hv]
  · norm_num [d,MonotoneOn]
theorem good : (model p).feasible d x := by
  refine ⟨fun _ => measurable_const,?_⟩
  intro n
  apply Filter.eventually_of_forall
  intro w
  cases n with
  | zero => norm_num [d,x,act,stock]
  | succ n => simp [x,d,act,stock,le_max_right]
theorem bad (y : (submitted p).Raw d) (h : (submitted p).feasible d y)
    (he : (submitted p).observe d y = x) : False := by
  change y.1 = x at he
  have a := h.2.1 1 (fun _ => -1)
  have hn : ¬(∀ i : Fin 1, (fun _ : Nat => (-1 : ℝ)) i.val ≥ 0) := by
    intro hh
    have hh' := hh 0
    norm_num at hh'
  rw [he, if_neg hn] at a
  exact one_ne_zero (congrArg Prod.snd a)
end
end WaterPolicy

open WaterPolicy
theorem verified : ¬ (∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  obtain ⟨y,hy,he,_⟩ := ((h p).2 d legal x ((WholeReference.model p).value d x)).mp
    ⟨x,good,rfl,rfl⟩
  exact bad y hy he
#print axioms verified
