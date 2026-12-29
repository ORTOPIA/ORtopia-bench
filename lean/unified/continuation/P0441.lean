import Submission
import PlanGraph
import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Subsidy
open SubsidyEconomicResponse MeasureTheory Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4100000
set_option maxRecDepth 13000

abbrev p : WholeReference.Parameter := ()
def μ : Measure ℝ := volume.restrict (Icc 0 1)
def d : Input := ⟨1,1,2,2,fun t => if t = 2 then μ else 0⟩
def x : Plan := ⟨1,2,1⟩
lemma mass : μ univ = 1 := by
  simp [μ,Real.volume_Icc]
lemma cdf (z : ℝ) : (μ (Iic z)).toReal = max 0 (min 1 z) := by
  have ei : Iic z ∩ Icc (0:ℝ) 1 = Icc 0 (min 1 z) := by
    ext a
    simp only [mem_inter_iff,mem_Iic,mem_Icc,le_min_iff]
    exact ⟨fun h => ⟨h.2.1,h.2.2,h.1⟩,fun h => ⟨h.2.2,h.1,h.2.1⟩⟩
  rw [μ,Measure.restrict_apply measurableSet_Iic,ei,Real.volume_Icc,sub_zero]
  rcases le_total 0 (min 1 z) with h|h
  · rw [ENNReal.toReal_ofReal h,max_eq_right h]
  · simp [ENNReal.ofReal_of_nonpos h,max_eq_left h]
lemma support : ∀ᵐ t ∂μ, t ∈ Icc (0:ℝ) 1 := ae_restrict_mem measurableSet_Icc
lemma law : d.demand 2 = μ := if_pos rfl
theorem legal : (WholeReference.model p).accepts d := by
  refine ⟨⟨by norm_num [d],le_rfl,?_⟩,by norm_num [d],by norm_num [d],3,1,by norm_num,by norm_num [d],?_⟩
  · intro t ht
    have et : t = 2 := le_antisymm ht.2 ht.1
    rw [et,law]
    exact ⟨⟨mass⟩,1,zero_le_one,support⟩
  · intro t ht z
    have et : t = 2 := le_antisymm ht.2 ht.1
    rw [et,law,cdf]
    norm_num
def sale (q : ℝ) := ∫ z, min q z ∂μ
lemma ints (q : ℝ) : Integrable (fun z => min q z) μ :=
  (continuous_const.min continuous_id').integrableOn_Icc
lemma mono (q : ℝ) : (fun z => min q z) ≤ᵐ[μ] (fun z => min 1 z) := by
  filter_upwards [support] with z hz
  rw [min_eq_right hz.2]
  exact min_le_right _ _
lemma opt (q : ℝ) : sale q ≤ sale 1 := integral_mono_ae (ints q) (ints 1) (mono q)
lemma tie (q : ℝ) (h : sale 1 ≤ sale q) : 1 ≤ q := by
  have ae := (integral_eq_iff_of_ae_le (ints q) (ints 1) (mono q)).mp (le_antisymm (opt q) h)
  have eq : μ (Iic q) = μ univ := by
    apply measure_congr
    filter_upwards [support,ae] with z hz he
    change min q z = min 1 z at he
    rw [min_eq_right hz.2] at he
    exact propext <| iff_of_true (show z ≤ q from he ▸ min_le_left q z) (mem_univ z)
  have ec := cdf q
  simp only [eq,mass] at ec
  rw [ENNReal.one_toReal] at ec
  rcases le_max_iff.mp (le_of_eq ec) with h0|h1
  · linarith
  · exact (le_min_iff.mp h1).2
lemma profit (q : ℝ) :
    (2:ℝ)*(∫ z, min q z ∂(d.demand 2))-(d.cost-1)*q = 2*sale q := by
  rw [law]
  simp [d,sale]
theorem good : (WholeReference.model p).feasible d x := by
  refine ⟨zero_le_one,by norm_num [d,x],⟨⟨le_rfl,le_rfl,zero_le_one⟩,?_⟩,?_⟩
  · intro t q ht
    have et : t = 2 := le_antisymm ht.2.1 ht.1
    subst t
    exact (profit q).trans_le ((mul_le_mul_of_nonneg_left (opt q) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      (profit 1).symm)
  · intro t q ht
    refine ⟨ht.1.1,?_⟩
    intro et
    subst t
    have e := ht.2 2 1 ⟨le_rfl,le_rfl,zero_le_one⟩
    have v := (profit 1).symm.trans_le (e.trans_eq (profit q))
    exact tie q (by linarith)
theorem bad (y : (submitted p).Raw d) (h : (submitted p).feasible d y) : False := by
  have h0 := h.1 2 ⟨le_rfl,le_rfl⟩ (1/2)
  have h1 : (∫ z, if z ≤ (1/2:ℝ) then (1:ℝ) else 0 ∂μ) = (1:ℝ)/2 := by
    have hi := integral_indicator_one (μ := μ) (s := Iic (1/2:ℝ)) measurableSet_Iic
    rw [cdf] at hi
    norm_num [indicator] at hi
    exact hi
  simp only [law,h1] at h0
  norm_num [d] at h0
end
end Subsidy
open Subsidy
theorem verified : ¬ (∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  obtain ⟨y,hy,_⟩ := ((h p).2 d legal x ((WholeReference.model p).value d x)).mp
    ⟨x,good,rfl,rfl⟩
  exact bad y hy
#print axioms verified
