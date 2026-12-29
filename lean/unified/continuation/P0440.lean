import Submission
import PlanGraph
import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
set_option maxHeartbeats 2900000
set_option maxRecDepth 4700
set_option linter.unusedVariables false
namespace Example440
open TradeCreditEconomicResponse MeasureTheory Set
noncomputable section
def μ : Measure ℝ := StieltjesFunction.id.measure.restrict (Ioc 0 1)
def dens : ℝ → ℝ := (Ioc (0:ℝ) 1).indicator (fun _ => 1)
def d : Input := ⟨μ,dens,2,1/2,0,0⟩
lemma mass : μ univ = 1 := by
  rw [μ,Measure.restrict_apply MeasurableSet.univ, univ_inter, StieltjesFunction.measure_Ioc]
  change ENNReal.ofReal ((1:ℝ)-0) = 1
  norm_num
lemma cdf (z : ℝ) : (μ (Iic z)).toReal = max 0 (min 1 z) := by
  have he : Iic z ∩ Ioc (0:ℝ) 1 = Ioc 0 (min 1 z) := by
    ext x
    simp only [mem_inter_iff,mem_Iic,mem_Ioc,le_min_iff]
    tauto
  rw [μ,Measure.restrict_apply measurableSet_Iic,he,StieltjesFunction.measure_Ioc]
  change (ENNReal.ofReal (min 1 z - 0)).toReal = _
  rw [sub_zero,ENNReal.toReal_ofReal',max_comm]
lemma surv (z : ℝ) (hz : 0 ≤ z) : (d.demand (Ioi z)).toReal = max 0 (1-z) := by
  have he : Ioi z ∩ Ioc (0:ℝ) 1 = Ioc z 1 := by
    ext x
    simp only [mem_inter_iff,mem_Ioi,mem_Ioc]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,lt_of_le_of_lt hz h.1,h.2⟩⟩
  change (μ (Ioi z)).toReal = _
  rw [μ,Measure.restrict_apply measurableSet_Ioi,he,StieltjesFunction.measure_Ioc]
  change (ENNReal.ofReal (1-z)).toReal = _
  rw [ENNReal.toReal_ofReal',max_comm]
theorem valid : (WholeReference.model ()).accepts d := by
  have hd : Measurable dens := measurable_const.indicator measurableSet_Ioc
  have hv : ∀ᵐ x ∂μ, 0 ≤ x := by
    filter_upwards [show ∀ᵐ x ∂μ, x ∈ Ioc (0:ℝ) 1 from ae_restrict_mem measurableSet_Ioc] with x hx
    exact hx.1.le
  have fin : StieltjesFunction.id.measure (Ioc 0 1) ≠ ⊤ := by
    rw [StieltjesFunction.measure_Ioc]; exact ENNReal.ofReal_ne_top
  refine ⟨⟨by norm_num [d],by norm_num [d],by norm_num [d],⟨mass⟩,hv,hd,?_,?_,?_,?_⟩,
    by norm_num [d],by norm_num [d],1,by norm_num,fun x => by simpa [d] using cdf x⟩
  · exact Filter.eventually_of_forall (fun x => by change 0 ≤ dens x; unfold dens; rw [indicator];split <;> norm_num)
  · have hl : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 1) StieltjesFunction.id.measure :=
      integrableOn_const.mpr (Or.inr (lt_top_iff_ne_top.mpr fin))
    exact hl.integrable_indicator measurableSet_Ioc
  · intro z
    change (μ (Iic z)).toReal = ∫ x in Iic z, dens x ∂StieltjesFunction.id.measure
    rw [μ,Measure.restrict_apply measurableSet_Iic,dens,integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,inter_comm, setIntegral_const]
    simp
  · refine ⟨fun x => (1-x)⁻¹,?_,?_⟩
    · intro x hx y hy hxy
      have hy' : 0 < (d.demand (Ioi y)).toReal := hy.2
      rw [surv y hy.1] at hy'
      have h1 : y < 1 := by simpa using hy'
      simpa only [one_div] using one_div_le_one_div_of_le (sub_pos.mpr h1) (show 1-y ≤ 1-x by linarith)
    · have hzero : ∀ᵐ x ∂StieltjesFunction.id.measure, x ≠ (0:ℝ) := by
        rw [ae_iff]
        simp only [ne_eq,not_not]
        change StieltjesFunction.id.measure {(0:ℝ)} = 0
        rw [StieltjesFunction.measure_singleton, StieltjesFunction.id_leftLim, StieltjesFunction.id_apply, id_eq, sub_self, ENNReal.ofReal_zero]
      filter_upwards [hzero] with x hx
      intro h0 hp
      change 0 < (d.demand (Ioi x)).toReal at hp
      change (1-x)⁻¹ * (d.demand (Ioi x)).toReal = dens x
      rw [surv x h0] at hp ⊢
      have ha : 0 < 1-x := sub_pos.mpr (by simpa using hp)
      rw [max_eq_right ha.le,inv_mul_cancel ha.ne',dens,indicator_of_mem (show x ∈ Ioc (0:ℝ) 1 from ⟨lt_of_le_of_ne h0 (Ne.symm hx),by linarith⟩)]


-- Realized cash margin is positive up to 1/2 and nonpositive thereafter.
def gap (z : ℝ) := max 0 (1-z)
def gain (a b : ℝ) :=
  (∫ z in Set.Ioc a b, (d.demand (Set.Ioi z)).toReal ∂StieltjesFunction.id.measure)
lemma convert_gain (a b : ℝ) (ha : 0 ≤ a) :
    gain a b = ∫ z in Set.Ioc a b, gap z := by
  rw [gain,← Real.volume_eq_stieltjes_id]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
  exact surv z (ha.trans hz.1.le)
lemma cont_gap : Continuous gap :=
  continuous_const.max (continuous_const.sub continuous_id')
lemma gain_nonneg (a b : ℝ) : 0 ≤ gain a b :=
  integral_nonneg fun z => ENNReal.toReal_nonneg
lemma gain_le_one (a b : ℝ) (ha : 0 ≤ a) : gain a b ≤ 1 := by
  rw [convert_gain a b ha]
  let g : ℝ → ℝ := fun _ => 1
  have hc : Continuous g := continuous_const
  have he : (∫ z in Set.Ioc (0:ℝ) 1, g z) = 1 := by
    simp [g,setIntegral_const,Real.volume_Ioc]
  refine le_trans ?_ he.le
  rw [← integral_indicator measurableSet_Ioc,← integral_indicator measurableSet_Ioc]
  apply integral_mono (cont_gap.integrableOn_Ioc.integrable_indicator measurableSet_Ioc)
    (hc.integrableOn_Ioc.integrable_indicator measurableSet_Ioc)
  intro z
  by_cases h : z ∈ Set.Ioc a b
  · rw [Set.indicator_of_mem h]
    have hz := ha.trans_lt h.1
    by_cases he' : z ≤ 1
    · rw [Set.indicator_of_mem (show z ∈ Set.Ioc (0:ℝ) 1 from ⟨hz,he'⟩)]
      exact max_le zero_le_one (by change 1-z ≤ 1; linarith)
    · rw [Set.indicator_of_not_mem (show z ∉ Set.Ioc (0:ℝ) 1 from fun h' => he' h'.2)]
      exact max_le le_rfl (by linarith)
  · rw [Set.indicator_of_not_mem h]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) z

def margin (z : ℝ) := gap z - 1/2
lemma profit_margin (q : ℝ) (hq : 0 ≤ q) :
    gain 0 q - gain q 0 - (1/2)*q = ∫ z in Set.Ioc 0 q, margin z := by
  rw [convert_gain 0 q le_rfl,convert_gain q 0 hq,Set.Ioc_eq_empty_of_le hq,Measure.restrict_empty,integral_zero_measure,sub_zero]
  have hc : Continuous (fun _ : ℝ => (1:ℝ)/2) := continuous_const
  unfold margin
  rw [integral_sub (cont_gap.integrableOn_Ioc) (hc.integrableOn_Ioc),
    setIntegral_const,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal hq,smul_eq_mul,mul_comm q]
lemma best_margin (q : ℝ) :
    (∫ z in Set.Ioc 0 q, margin z) ≤ ∫ z in Set.Ioc 0 (1/2:ℝ), margin z := by
  have hc : Continuous margin := cont_gap.sub continuous_const
  rw [← integral_indicator measurableSet_Ioc,← integral_indicator measurableSet_Ioc]
  apply integral_mono (hc.integrableOn_Ioc.integrable_indicator measurableSet_Ioc)
    (hc.integrableOn_Ioc.integrable_indicator measurableSet_Ioc)
  intro z
  by_cases h : z ∈ Set.Ioc (0:ℝ) (1/2)
  · rw [Set.indicator_of_mem h]
    by_cases e : z ∈ Set.Ioc (0:ℝ) q
    · rw [Set.indicator_of_mem e]
    · rw [Set.indicator_of_not_mem e]
      exact sub_nonneg.mpr ((show 1/2 ≤ 1-z by linarith [h.2]).trans (le_max_right _ _))
  · rw [Set.indicator_of_not_mem h]
    by_cases e : z ∈ Set.Ioc (0:ℝ) q
    · rw [Set.indicator_of_mem e]
      have hz : ¬z ≤ 1/2 := fun hz => h ⟨e.1,hz⟩
      exact sub_nonpos.mpr (max_le (by norm_num) (by linarith))
    · rw [Set.indicator_of_not_mem e]

def offer : Plan := ⟨⟨1/2,1/2⟩,⟨1/2,1/2,0,0⟩⟩
theorem good : (WholeReference.model ()).feasible d offer := by
  refine ⟨le_rfl,le_rfl,by norm_num [offer],?_,?_⟩
  · refine ⟨by norm_num [offer],le_rfl,le_rfl,by norm_num [offer],?_⟩
    rw [if_pos (by norm_num [offer,d])]
    exact ⟨rfl,rfl⟩
  · intro y h
    have hq : 0 ≤ y.quantity := h.1.trans h.2.1
    change (if (1/2:ℝ)*y.cashQuantity < 2 then
      gain 0 y.quantity - gain y.quantity 0 - 1/2*y.quantity
      else gain y.totalThreshold y.quantity - gain y.quantity y.totalThreshold - 2) ≤
        if (1/2:ℝ)*(1/2) < 2 then gain 0 (1/2) - gain (1/2) 0 - 1/2*(1/2)
        else gain 0 (1/2) - gain (1/2) 0 - 2
    rw [if_pos (by norm_num : (1/2:ℝ)*(1/2) < 2)]
    split
    · rw [profit_margin _ hq,profit_margin _ (by norm_num)]
      exact best_margin _
    · have hy : 0 ≤ y.totalThreshold := by
        rw [h.2.2.2.1]
        exact add_nonneg h.2.2.1 (mul_nonneg (by norm_num [offer]) (sub_nonneg.mpr h.2.1))
      have positive := best_margin 0
      rw [Set.Ioc_self,Measure.restrict_empty,integral_zero_measure] at positive
      rw [profit_margin _ (by norm_num)]
      linarith [gain_le_one y.totalThreshold y.quantity hy,gain_nonneg y.quantity y.totalThreshold]

theorem impossible (y : (submitted ()).Raw d) (hy : (submitted ()).feasible d y)
    (he : (submitted ()).observe d y = offer) : False := by
  rcases y with ⟨plan,aux⟩
  change plan = offer at he
  subst plan
  have upper := hy.2.1.2.2.2.2.2.2.1
  have bound := hy.2.2.2.2.2.2.2.1.1 (by norm_num [offer])
  change (1/2:ℝ) ≤ 2*(∫ z, z ∂d.demand) at upper
  change 2*(∫ z, z ∂d.demand)*(1-1/2) = 1/2*(2*(∫ z, z ∂d.demand)*(1-1/2)) at bound
  linarith
end
end Example440
open Example440
theorem verified : ¬ (∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  obtain ⟨y,hy,he,_⟩ := ((h ()).2 d valid offer ((WholeReference.model ()).value d offer)).mp
    ⟨offer,good,rfl,rfl⟩
  exact impossible y hy he
#print axioms verified
