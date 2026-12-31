import Submission
import PlanGraph
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FrozenQuotes
open ArrivalLearning MeasureTheory PlanGraph
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

def one : Parameter := ⟨1,1⟩
def data : Input one where
  discount := 1
  shape := fun _ => 1
  rate := fun _ => 1
  weight := fun _ => 1
  valid := by simp
  sumWeight := by simp [one]
  cdf := fun x => 1 - Real.exp (-(max x 0))
  density := fun x => Real.exp (-x)
  quantile := fun u => -Real.log u

theorem accepted : (WholeReference.model one).accepts data := by
  change valuationLaw data
  refine ⟨by decide, Real.measurable_log.neg,?_,?_,?_,?_⟩
  · intro u h
    exact neg_nonneg.mpr (Real.log_nonpos h.1.le h.2.le)
  · intro y
    have h : Real.exp (-(max y 0)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))
    have h0 := Real.exp_pos (-(max y 0))
    refine ⟨sub_nonneg.mpr h,sub_le_self _ h0.le,?_,?_⟩
    · intro e
      simp [data,max_eq_right e]
    · have law : {u : ℝ | u ∈ Set.Ioo (0:ℝ) 1 ∧ data.quantile u < y} =
            Set.Ioo (Real.exp (-y)) 1 := by
        ext u
        change ((0<u ∧ u<1) ∧ -Real.log u < y) ↔ Real.exp (-y) < u ∧ u < 1
        constructor
        · rintro ⟨⟨a,b⟩,c⟩
          exact ⟨(Real.lt_log_iff_exp_lt a).mp (by linarith),b⟩
        · rintro ⟨a,b⟩
          have pos := lt_trans (Real.exp_pos _) a
          have c := (Real.lt_log_iff_exp_lt pos).mpr a
          exact ⟨⟨pos,b⟩,by linarith⟩
      rw [law,Real.volume_Ioo]
      by_cases e : 0 ≤ y
      · simp [data,max_eq_left e]
      · have g : 1 ≤ Real.exp (-y) := Real.one_le_exp_iff.mpr (by linarith)
        simp [data,max_eq_right (le_of_not_ge e),ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr g)]
  · intro x hx
    have de : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_id' x).neg.exp
    refine ⟨(Real.exp_pos _).le,?_,de.differentiableAt⟩
    have g : HasDerivAt (fun y : ℝ => 1 - Real.exp (-y)) (Real.exp (-x)) x := by
      simpa using de.const_sub 1
    apply g.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with y hy
    simp [data,max_eq_left hy.le]
  · intro x y hx hy _ _
    simp [demand,data,max_eq_left hx.le,max_eq_left (hx.le.trans hy), (Real.exp_pos _).ne']

def negative : Realization one := ⟨fun _ _ => -1, fun _ b t => b + t⟩
theorem realizable : (WholeReference.model one).feasible data negative := by
  change admissible data negative
  intro i
  refine ⟨measurable_const,measurable_fst.add measurable_snd,?_,?_⟩
  · intro b t _ _
    norm_num [demand,data,negative,intervalIntegral.integral_const]
  · intro b t u _ _ _
    exact (add_assoc b t u).symm

theorem nonnegative (x : (submitted one).Raw data) (h : (submitted one).feasible data x) :
    0 ≤ x.1 ⟨0,by decide⟩ ⟨0,by simp⟩ := by
  rw [h.1]
  exact (h.2.2.2.1.1.1 0 (by decide)).2 0 le_rfl

theorem separate : ¬ Equivalent (WholeReference.model one) (submitted one) := by
  apply refOnly (a:=WholeReference.model one) (b:=submitted one) data negative accepted realizable
  rintro ⟨x,hx,obs,_⟩
  have a := nonnegative x hx
  change x.1 = _ at obs
  rw [obs] at a
  change (0:ℝ) ≤ -1 at a
  norm_num at a
end
end FrozenQuotes
#print axioms FrozenQuotes.accepted
#print axioms FrozenQuotes.realizable
#print axioms FrozenQuotes.nonnegative
#print axioms FrozenQuotes.separate

theorem FrozenQuotes.notEquivalent : ¬ (∀ p, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) :=
  fun h => FrozenQuotes.separate (h _)
#print axioms FrozenQuotes.notEquivalent
