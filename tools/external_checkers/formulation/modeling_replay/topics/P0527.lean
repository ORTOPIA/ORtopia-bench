import Mathlib
import Mathlib.Probability.Distributions.Geometric
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
namespace RepairTail
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
def prob : PMF ℕ := geometricPMF (p:=(3/4:ℝ)) (by norm_num) (by norm_num)
def duration (n:ℕ) : ℝ := 2^n
def moment (k:ℕ) := ∫⁻ n, ENNReal.ofReal ((duration n)^k) ∂prob.toMeasure
theorem weighted (n : ℕ) :
    ENNReal.ofReal (duration n) * prob.toMeasure {n} =
    ENNReal.ofReal ((3/4:ℝ)*(1/2:ℝ)^n) := by
  rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
  change ENNReal.ofReal ((2:ℝ)^n) * ENNReal.ofReal ((1-3/4:ℝ)^n*(3/4))=_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply congrArg ENNReal.ofReal
  rw [← mul_assoc,← mul_pow]
  norm_num [mul_comm]
theorem weightedSquare (n : ℕ) :
    ENNReal.ofReal ((duration n)^2) * prob.toMeasure {n} = ENNReal.ofReal (3/4:ℝ) := by
  rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
  change ENNReal.ofReal (((2:ℝ)^n)^2) * ENNReal.ofReal ((1-3/4:ℝ)^n*(3/4))=_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply congrArg ENNReal.ofReal
  rw [← pow_mul,Nat.mul_comm, pow_mul,← mul_assoc,← mul_pow]
  norm_num
theorem moments : moment 1 = ENNReal.ofReal (3/2:ℝ) ∧ moment 2 = ⊤ := by
  constructor
  · rw [moment,lintegral_countable']
    simp only [pow_one,weighted]
    have hs := (hasSum_geometric_of_lt_one (show 0≤(1/2:ℝ) by norm_num) (by norm_num)).mul_left (3/4:ℝ)
    rw [← ENNReal.ofReal_tsum_of_nonneg (by intro n; positivity) hs.summable,hs.tsum_eq]
    norm_num
  · rw [moment,lintegral_countable']
    simp only [weightedSquare]
    apply ENNReal.tsum_const_eq_top_of_ne_zero
    norm_num
theorem reject : (∀ n, 0 < duration n) ∧
    (0 < moment 1 ∧ moment 1 < ⊤) ∧ ¬moment 2 < ⊤ := by
  obtain ⟨h1,h2⟩ := moments
  simp only [h1,h2]
  refine ⟨fun n => pow_pos (by norm_num) n,⟨?_,ENNReal.ofReal_lt_top⟩,lt_irrefl _⟩
  exact ENNReal.ofReal_pos.mpr (by norm_num)
#print axioms moments
#print axioms reject
end
end RepairTail

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace P0527
noncomputable section
abbrev Place := ℝ × ℝ
def side : Set ℝ := Icc 0 1
def leftSide : Set ℝ := Icc 0 (1/2)
def strip : Set Place := leftSide ×ˢ side
def intervalLaw : Measure ℝ := volume.restrict side
def square : Measure Place := intervalLaw.prod intervalLaw
theorem sideMass : intervalLaw side = 1 := by
  simp [intervalLaw,side,Measure.restrict_apply,measurableSet_Icc,Real.volume_Icc]
instance : IsProbabilityMeasure intervalLaw := ⟨by
  simp [intervalLaw,side,Real.volume_Icc]⟩
theorem stripMeas : MeasurableSet strip := measurableSet_Icc.prod measurableSet_Icc
theorem stripMass : square strip = ENNReal.ofReal (1/2) := by
  have sub : leftSide ⊆ side := Icc_subset_Icc le_rfl (by norm_num)
  rw [square,strip,Measure.prod_prod,sideMass,mul_one]
  rw [intervalLaw,Measure.restrict_apply (show MeasurableSet leftSide from measurableSet_Icc),inter_eq_left.mpr sub, leftSide,Real.volume_Icc,sub_zero]
open Classical in
def dur (z : Place) : ℝ := if z ∈ strip then 2 else 1
theorem durMeas : Measurable dur := by
  classical
  apply Measurable.ite stripMeas measurable_const measurable_const
theorem bounds (z : Place) : 1 ≤ dur z ∧ dur z ≤ 2 := by
  unfold dur; split <;> norm_num
theorem preTwo : dur ⁻¹' {2} = strip := by
  ext1 z
  by_cases h : z ∈ strip <;> simp [dur,h]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable (X : ℕ → Ω → Place)
def service (i : ℕ) (w : Ω) := dur (X i w)
theorem iidService (hind : iIndepFun (fun _ : ℕ => inferInstance) X P) :
    iIndepFun (fun _ : ℕ => inferInstance) (service X) P := by
  apply (iIndepFun_iff_measure_inter_preimage_eq_mul _ _).mpr
  intro S sets hs
  apply (iIndepFun_iff_measure_inter_preimage_eq_mul _ _).mp hind S
    (sets := fun i => dur ⁻¹' sets i) (fun i hi => durMeas (hs i hi))
theorem commonServiceLaw (hm : ∀ i, Measurable (X i)) (hx : ∀ i, P.map (X i) = square) (i : ℕ) :
    P.map (service X i) = square.map dur := by
  rw [← hx i,Measure.map_map durMeas (hm i)]
  rfl
theorem spatialExcludesProduct (hm : ∀ i, Measurable (X i)) (hx : ∀ i, P.map (X i) = square)
    (i : ℕ) : ¬ IndepFun (X i) (service X i) P := by
  intro hind
  have h := indepFun_iff_measure_inter_preimage_eq_mul.mp hind strip ({2}:Set ℝ) stripMeas (measurableSet_singleton _)
  have eqevent : service X i ⁻¹' {2} = X i ⁻¹' strip := by
    change X i ⁻¹' (dur ⁻¹' {2}) = _
    rw [preTwo]
  rw [eqevent,inter_self] at h
  have m : P (X i ⁻¹' strip) = ENNReal.ofReal (1/2) := by
    rw [← Measure.map_apply (hm i) stripMeas,hx,stripMass]
  rw [m,← ENNReal.ofReal_mul (by norm_num)] at h
  have neq := congrArg ENNReal.toReal h
  norm_num at neq
theorem squareMoments :
    (∫ z, dur z ∂square) = 3/2 ∧ (∫ z, (dur z)^2 ∂square) = 5/2 := by
  letI : IsProbabilityMeasure square := inferInstanceAs (IsProbabilityMeasure (intervalLaw.prod intervalLaw))
  have eq1 : dur = fun z => (1:ℝ) + strip.indicator (fun _ => (1:ℝ)) z := by
    funext z; by_cases h:z∈strip <;> simp [dur,h] <;> norm_num
  have eq2 : (fun z => (dur z)^2) = fun z => (1:ℝ) + strip.indicator (fun _ => (3:ℝ)) z := by
    funext z; by_cases h:z∈strip <;> simp [dur,h] <;> norm_num
  constructor
  · rw [eq1,integral_add (integrable_const _) ((integrable_const _).indicator stripMeas),integral_const,integral_indicator_const _ stripMeas,stripMass]
    norm_num [smul_eq_mul]
  · rw [eq2,integral_add (integrable_const _) ((integrable_const _).indicator stripMeas),integral_const,integral_indicator_const _ stripMeas,stripMass]
    norm_num [smul_eq_mul]
theorem noProductLaw (hm : ∀ i, Measurable (X i)) (hx : ∀ i, P.map (X i) = square) (i : ℕ) :
    P.map (fun w => (X i w,service X i w)) ≠ square.prod (square.map dur) := by
  intro h
  letI : IsProbabilityMeasure square := inferInstanceAs (IsProbabilityMeasure (intervalLaw.prod intervalLaw))
  letI : IsProbabilityMeasure (square.map dur) := isProbabilityMeasure_map durMeas.aemeasurable
  have hj := congrArg (fun m : Measure (Place × ℝ) => m (strip ×ˢ ({2}:Set ℝ))) h
  have m : P (X i ⁻¹' strip) = ENNReal.ofReal (1/2) := by
    rw [← Measure.map_apply (hm i) stripMeas,hx,stripMass]
  have ei : service X i ⁻¹' {2} = X i ⁻¹' strip := by
    change X i ⁻¹' (dur ⁻¹' {2}) = _
    rw [preTwo]
  change (P.map _) _ = (square.prod (square.map dur)) _ at hj
  have hmj : Measurable (fun w => (X i w,service X i w)) := (hm i).prod_mk (durMeas.comp (hm i))
  rw [Measure.map_apply hmj (stripMeas.prod (measurableSet_singleton (2:ℝ))),
      Measure.prod_prod, Measure.map_apply durMeas (measurableSet_singleton _),preTwo,stripMass] at hj
  change P ((X i ⁻¹' strip) ∩ (service X i ⁻¹' {2})) = _ at hj
  rw [ei,inter_self,m,← ENNReal.ofReal_mul (by norm_num)] at hj
  have neq := congrArg ENNReal.toReal hj
  norm_num at neq
#print axioms squareMoments
#print axioms noProductLaw
/-- The input already supplies an i.i.d. uniform location sequence. Keep it
and its original independent Poisson clock, and choose service durations
using the left half of the square. All duration marks are i.i.d., measurable,
bounded and strictly positive with identical marginal law. Nevertheless
at EVERY arrival the cross-mark product rule fails on measurable events. -/
theorem counterexample (hm : ∀ i, Measurable (X i)) (hx : ∀ i, P.map (X i) = square)
    (hind : iIndepFun (fun _ : ℕ => inferInstance) X P) :
    iIndepFun (fun _ : ℕ => inferInstance) (service X) P ∧
    (∀ i, P.map (service X i) = square.map dur) ∧
    (∀ i w, 1 ≤ service X i w ∧ service X i w ≤ 2) ∧
    (∀ i, ¬ IndepFun (X i) (service X i) P) :=
  ⟨iidService X hind, commonServiceLaw X hm hx,fun i w => bounds (X i w),spatialExcludesProduct X hm hx⟩
#print axioms stripMass
#print axioms counterexample
end
end P0527
