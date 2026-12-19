import WholeReference
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

open scoped BigOperators
open WholeReference
namespace Supplemental
noncomputable section
open MeasureTheory Set
open scoped ENNReal
abbrev O := Fin 3
abbrev p : Parameter := ⟨O,⊤⟩
def price (i : O) : ℝ := if i=0 then 0 else 1
def scale (i : O) : ℝ := if i=2 then 2 else price i
def law : Measure O := (2:ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2:ℝ≥0∞)⁻¹ • Measure.dirac 1
def d : Input p := ⟨law,fun _=>price,scale,fun _=>0,fun _=>price,1,0,-1,1⟩
theorem hist {t : ℝ} (ht : 0≤t) : history d t=MeasurableSpace.comap price inferInstance := by
  apply le_antisymm
  · apply iSup_le;intro s;exact le_rfl
  · exact le_iSup_of_le (⟨0,le_rfl,ht⟩ : {s:ℝ // 0≤s ∧ s≤t}) le_rfl
theorem events (e : Set O) (he : @MeasurableSet _ (history d 1) e) : (1:O)∈e ↔ (2:O)∈e := by
  rw [hist (by norm_num)] at he
  obtain ⟨s,_,rfl⟩:=he
  change price 1 ∈ s ↔ price 2 ∈ s
  rfl
theorem measurablePrice : Measurable price := by intro _ _;trivial
theorem measurableScale : Measurable scale := by intro _ _;trivial
theorem agree : scale =ᵐ[law] price := by
  change ∀ᵐ i ∂law, scale i=price i
  rw [law,ae_add_measure_iff];constructor <;> apply ae_smul_measure <;> apply (ae_dirac_iff (by trivial)).mpr <;> rfl
theorem prob : IsProbabilityMeasure law := by
  constructor;norm_num [law,Measure.add_apply,Measure.smul_apply,ENNReal.inv_two_add_inv_two]
theorem intPrice : Integrable price law := by
  letI:=prob
  apply (integrable_const (1:ℝ)).mono' measurablePrice.aestronglyMeasurable
  apply MeasureTheory.ae_of_all _;intro i;fin_cases i <;> norm_num [price,Fin.ext_iff]
theorem certificate : (model p).accepts d ∧ ¬ (0≤d.budget) := by
  constructor
  · refine ⟨prob,by norm_num [d],by norm_num [d],by norm_num [d],by norm_num [d],?_,measurableScale,intPrice.congr agree.symm,?_,?_,?_,?_⟩
    · intro w;fin_cases w <;> norm_num [d,scale,price,Fin.ext_iff]
    · intro h
      have he:=events _ (h (measurableSet_singleton (2:ℝ)))
      have two : (2:O)∈scale ⁻¹' {(2:ℝ)} := by simp [scale]
      have one:=he.mpr two
      norm_num [scale,price,d,Fin.ext_iff] at one
    · intro t ht _
      refine ⟨?_,intPrice,?_,?_,measurablePrice,intPrice⟩
      · rw [hist ht];exact Measurable.of_comap_le le_rfl
      · intro w;fin_cases w <;> norm_num [d,price,Fin.ext_iff]
      · intro a _;exact integral_congr_ae (ae_restrict_of_ae agree.symm)
    · intros;exact ⟨le_rfl,fun _ _=>rfl⟩
    · intro indep
      let a:=price ⁻¹' ({(0:ℝ)} : Set ℝ)
      have ma : @MeasurableSet O (history d 1) a := by
        rw [hist (by norm_num)];exact ⟨_,measurableSet_singleton _,rfl⟩
      have h:=indep a ma {(0:ℝ)} (measurableSet_singleton _)
      have allMeas (e : Set O) : MeasurableSet e := by trivial
      change law (a ∩ scale ⁻¹' {0})=law a * law (scale ⁻¹' {0}) at h
      simp only [law,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply' _ (allMeas _),smul_eq_mul] at h
      have contra := congrArg ENNReal.toReal h
      norm_num [a,scale,price,Set.indicator,ENNReal.toReal_mul,ENNReal.toReal_inv,Fin.ext_iff] at contra
  · norm_num [d]
#print axioms certificate
end
end Supplemental
