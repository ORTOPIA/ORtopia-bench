import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.MeasureTheory.Measure.Dirac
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

namespace TrialP0455
/- R26 distinguishes nonnegative prices everywhere from nonnegativity
   almost surely. A fourth, publicly distinguishable state of mass zero
   tests exactly that distinction. All pricing and budget constraints
   below refer to the newly compiled supplier model. -/
abbrev par : GParam := ⟨Fin 4,⊤⟩
def d : GInput par := ⟨((1:ENNReal)/2) • MeasureTheory.Measure.dirac (0:Fin 4) + ((1:ENNReal)/2) • MeasureTheory.Measure.dirac (1:Fin 4), fun _ w => if w.val=3 then 2 else if w.val=1 then 1 else 0, fun w => (w.val:ℝ), fun _ => 0, fun _ w => if w.val=3 then 2 else if w.val=1 then 1 else 0, 2,1,4,1⟩
theorem admitted : (model par).accepts d := by
  let a : GInput par := d
  let f : Fin 4 → ℝ := fun w => if w.val=3 then 2 else if w.val=1 then 1 else 0
  let g : Fin 4 → ℝ := fun w => (w.val:ℝ)
  let μ := ((1:ENNReal)/2) • MeasureTheory.Measure.dirac (0:Fin 4) + ((1:ENNReal)/2) • MeasureTheory.Measure.dirac (1:Fin 4)
  have prob : MeasureTheory.IsProbabilityMeasure μ := by
    constructor
    simpa [μ,MeasureTheory.Measure.add_apply,MeasureTheory.Measure.smul_apply] using ENNReal.add_halves (1:ENNReal)
  have integrable : ∀ F : Fin 4 → ℝ, MeasureTheory.Integrable F μ := by
    intro F
    have h : ∀ v : Fin 4, MeasureTheory.Integrable F (MeasureTheory.Measure.dirac v) := by
      intro v
      apply (MeasureTheory.integrable_const (μ:=MeasureTheory.Measure.dirac v) (F v)).congr
      simp [MeasureTheory.ae_dirac_eq,Filter.EventuallyEq]
    exact ((h 0).smul_measure (by simp)).add_measure ((h 1).smul_measure (by simp))
  have agree : f =ᶠ[MeasureTheory.ae μ] g := by
    refine MeasureTheory.ae_add_measure_iff.mpr ⟨MeasureTheory.ae_smul_measure ?_ _,MeasureTheory.ae_smul_measure ?_ _⟩
    all_goals simp [MeasureTheory.ae_dirac_eq,f,g]
  have hist : ∀ t : ℝ, 0≤t → WholeReference.history a t = MeasurableSpace.comap f inferInstance := by
    intro t ht
    apply le_antisymm
    · exact iSup_le fun _ => le_rfl
    · exact le_iSup (fun s : {s : ℝ // 0 ≤ s ∧ s ≤ t} => MeasurableSpace.comap (a.market s.val) inferInstance) ⟨0,le_rfl,ht⟩
  refine ⟨prob,by norm_num [a,d],by norm_num [a,d],by norm_num [a,d],by norm_num [a,d],?_,?_,integrable g,?_,?_,?_,?_⟩
  · intro w
    exact Nat.cast_nonneg _
  · exact fun _ _ => trivial
  · rw [hist _ (by norm_num [a,d])]
    intro h
    have ex := h (show MeasurableSet (Set.Ici (2:ℝ)) from measurableSet_Ici)
    obtain ⟨b,hb,he⟩ := ex
    have equiv := Set.ext_iff.mp he
    have hh := (equiv (2:Fin 4)).mpr (show g 2 ∈ Set.Ici (2:ℝ) by norm_num [g])
    have hn := (equiv (0:Fin 4)).mp (show f 0 ∈ b from hh)
    change g 0 ∈ Set.Ici (2:ℝ) at hn
    norm_num [g] at hn
  · intro t ht _
    rw [hist t ht]
    refine ⟨Measurable.of_comap_le le_rfl,integrable f,?_,?_,fun _ _ => trivial,integrable f⟩
    · intro w
      change 0 ≤ f w
      simp only [f]
      split_ifs <;> norm_num
    · intro S _
      exact MeasureTheory.integral_congr_ae (MeasureTheory.ae_restrict_of_ae agree)
  · exact fun _ _ _ _ _ => ⟨le_rfl,fun _ _ => rfl⟩
  · intro indep
    let S := f ⁻¹' Set.Ici (1:ℝ)
    have hs : @MeasurableSet _ (WholeReference.history a a.finish) S := by
      rw [hist _ (by norm_num [a,d])]
      exact ⟨Set.Ici (1:ℝ),measurableSet_Ici,rfl⟩
    have he := indep S hs (Set.Ici 1) measurableSet_Ici
    change μ (S ∩ g ⁻¹' Set.Ici (1:ℝ)) = μ S * μ (g ⁻¹' Set.Ici (1:ℝ)) at he
    have hh := congrArg ENNReal.toReal he
    norm_num [μ,S,f,g,MeasureTheory.Measure.add_apply,MeasureTheory.Measure.smul_apply,MeasureTheory.Measure.dirac_apply,Set.indicator,ENNReal.toReal_mul,ENNReal.toReal_inv] at hh

def price : GPlan par := ⟨fun w => if w.val=3 then -1 else 0,0⟩

theorem offered : (submitted par).feasible d price := by
  refine ⟨⟨le_rfl,?_,?_⟩,?_⟩
  · norm_num [price,d,MeasureTheory.Measure.add_apply,MeasureTheory.Measure.smul_apply,
      MeasureTheory.Measure.dirac_apply,Set.indicator]
  · intro t E h
    change E {w : Fin 4 | (if w.val=3 then (-1:ℝ) else 0) ≤ t}
    have all : E Set.univ := h.1.1
    by_cases ht : 0 ≤ t
    · have e : {w : Fin 4 | (if w.val=3 then (-1:ℝ) else 0) ≤ t} = Set.univ := by
        ext w
        simp only [Set.mem_setOf_eq,Set.mem_univ,iff_true]
        split <;> linarith
      rw [e]
      exact all
    by_cases hn : -1 ≤ t
    · have i := h.2 0 1 ⟨le_rfl,by norm_num [d]⟩
      have e : {w : Fin 4 | (if w.val=3 then (-1:ℝ) else 0) ≤ t} =
          {w : Fin 4 | ¬(w ∈ {v : Fin 4 | d.market 0 v ≤ 1})} := by
        ext w
        simp only [Set.mem_setOf_eq,d]
        split_ifs <;> norm_num <;> first | exact hn | exact lt_of_not_ge ht
      rw [e]
      exact h.1.2.1 _ i
    · have e : {w : Fin 4 | (if w.val=3 then (-1:ℝ) else 0) ≤ t} =
          {w : Fin 4 | ¬(w ∈ (Set.univ : Set (Fin 4)))} := by
        ext w
        simp only [Set.mem_setOf_eq,Set.mem_univ,not_true_eq_false,iff_false]
        split <;> linarith
      rw [e]
      exact h.1.2.1 _ all
  · intro s _
    apply le_trans (b:=(0:ℝ))
    · apply le_of_eq
      apply MeasureTheory.integral_eq_zero_of_ae
      refine MeasureTheory.ae_add_measure_iff.mpr ⟨MeasureTheory.ae_smul_measure ?_ _,MeasureTheory.ae_smul_measure ?_ _⟩
      all_goals simp [MeasureTheory.ae_dirac_eq,price]
    · exact mul_nonneg (by norm_num [d]) ENNReal.toReal_nonneg

theorem separate : ¬ PlanGraph.Equivalent (model par) (submitted par) := by
  refine PlanGraph.candOnly d price admitted offered ?_
  rintro ⟨x,hx,h,_⟩
  have a := hx.2.1 (3:Fin 4)
  change x = price at h
  subst x
  change (0:ℝ) ≤ -1 at a
  norm_num at a
end TrialP0455
end
