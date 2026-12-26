import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import PlanGraph
import GraphTransfer
import Submission
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 6400
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
-- import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
-- import Mathlib.MeasureTheory.Function.Floor
-- import Mathlib.MeasureTheory.Integral.Bochner
-- import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
-- import Mathlib.Tactic.NormNum
open scoped BigOperators
open MeasureTheory Set
namespace BeforeArrival
/-- A deterministic renewal network: unit service times and arrival
    spacing two in both classes. The single shared server is critical.
    The initial queue (1,0) is the same at every scale. -/
abbrev sys : GParam := ⟨2,1,Unit⟩

def d : GInput sys where
  scale := 1
  discount := 1
  holding := fun i => if i = 0 then 1 else Real.exp 4
  needs := fun _ _ => True
  heavy := fun _ => True
  initial := fun i _ => if i = 0 then 1 else 0
  arrivals := fun _ _ t => ⌊t/2⌋
  completions := fun _ _ u => ⌊u⌋
  renewalTime := fun _ _ n => n
  measurable := fun f => Measurable f
  continuousPath := fun f => ContinuousOn f (Ici 0)
  increasesAt := fun f t => ∀ e : ℝ, 0 < e → ∃ u, t < u ∧ u < t + e ∧ f t < f u
  expect := fun f => f ()
  integral := fun f => ∫ t in Ici (0:ℝ), f t

def splitService : GPlan sys where
  service := fun _ _ t => t / 2

theorem ok : (gold sys).accepts d := by
  refine ⟨⟨by norm_num [d],by norm_num [d],by norm_num [sys],0,trivial⟩,?_,?_,?_,?_⟩
  · intro i
    refine ⟨?_,⟨0,trivial⟩,?_⟩
    · change (if i = 0 then (1:ℝ) else Real.exp 4) > 0
      split
      · exact zero_lt_one
      · exact Real.exp_pos _
    · intro w
      by_cases h : i = 0 <;> simp [d,h]
  · exact fun _ => ⟨0,trivial⟩
  · exact fun i j ne => (ne (Subsingleton.elim (i:Fin 1) j)).elim
  · exact fun _ _ _ => Or.inl (fun _ _ => trivial)

theorem idleZero (w : sys.Omega) (r : Fin sys.nResource) (t : ℝ) :
    t - (∑ i, if d.needs r i then splitService.service i w t else 0) = 0 := by
  simp only [d,sys,splitService,Fin.sum_univ_two,if_true]
  ring

theorem idleFun (w : sys.Omega) (r : Fin sys.nResource) :
    (fun t : ℝ => t - (∑ i, if d.needs r i then splitService.service i w t else 0)) =
       fun _ => 0 := funext (idleZero w r)

theorem goldFeas : (gold sys).feasible d splitService := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i t _
    exact measurable_const
  · intro w i
    refine ⟨by simp [splitService],?_,?_⟩
    · exact (continuous_id.div_const (2:ℝ)).continuousOn
    · exact fun _ _ h => div_le_div_of_nonneg_right h.2 (by norm_num)
  · intro w r
    refine ⟨idleZero w r 0,?_,?_⟩
    · rw [idleFun w r]
      exact continuousOn_const
    · intro s t _
      rw [idleZero, idleZero]
  · intro w t _ i
    refine ⟨?_,Int.floor_le _,?_⟩
    · by_cases e : i = 0 <;> simp [d,splitService,e]
    · change t/2 < ((⌊t/2⌋+1:ℤ):ℝ)
      simpa only [Int.cast_add, Int.cast_one] using Int.lt_floor_add_one (t/2)
  · intro w t _ r _
    rw [idleFun w r]
    constructor
    · intro h
      obtain ⟨u,_,_,absurdLt⟩ := h 1 zero_lt_one
      exact (lt_irrefl _ absurdLt).elim
    · intro h
      norm_num [sys,d,splitService,Fin.sum_univ_two] at h

theorem bad : ¬(submitted sys).feasible d splitService := by
  intro hx
  have h := hx.2.2.2.2.1 (1:Fin 2) () (1:ℝ) zero_le_one
  have hz : ⌊(1:ℝ)/2⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num,by norm_num⟩
  norm_num [d,splitService,hz] at h

/-- All submitted schedules leave class 1 nonempty during [2,3),
    unlike the reference witness. The obstruction changes actual
    queue paths, even after forgetting the service allocation. -/
theorem queueGap (y : GPlan sys) (hy : (submitted sys).feasible d y)
    (t : ℝ) (ht : t ∈ Ico (2:ℝ) 3) :
    d.completions 1 () (y.service 1 () t) <
    d.completions 1 () (splitService.service 1 () t) := by
  obtain ⟨ht,ht'⟩ := ht
  have haz : ⌊t/2⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith,by norm_num; linarith⟩
  have hc : ∀ s : ℝ, 0 ≤ s → s < 2 → y.service 1 () s ≤ 0 := by
    intro s hs hs'
    have hz : ⌊s/2⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith,by norm_num; linarith⟩
    have h := hy.2.2.2.2.1 1 () s hs
    simpa [d,hz] using h
  let s := (t+1)/2
  have hs : 0 ≤ s := by dsimp only [s]; linarith
  have hst : s ≤ t := by dsimp only [s]; linarith
  have hs2 : s < 2 := by dsimp only [s]; linarith
  have h := (((hy.2.2.1 0 ()).2.2 t (hs.trans hst)).2 s ⟨hs,hst⟩).2
  simp only [d,sys,Fin.sum_univ_two,if_true] at h
  have hy0 := ((hy.2.1 0 ()).2.2 t (hs.trans hst)).2.2 s ⟨hs,hst⟩
  change ⌊y.service 1 () t⌋ < ⌊t/2⌋
  rw [haz,Int.floor_lt]
  have hy1 := hc s hs hs2
  norm_num
  dsimp only [s] at h hy0 hy1
  linarith

def bill (y : GPlan sys) (i : Fin 2) (t : ℝ) :=
  Real.exp (-t) * ((↑((d.initial i () + ⌊t/2⌋) - ⌊y.service i () t⌋) : ℝ))
def charge (y : GPlan sys) (i : Fin 2) := ∫ t in Ici (0:ℝ), bill y i t

theorem price (y : GPlan sys) :
    (submitted sys).value d y = charge y 0 + Real.exp 4 * charge y 1 := by
  have e (i : Fin 2) :
      (∫ t in Ici (0:ℝ), if t ≥ 0 then bill y i t else 0) = charge y i := by
    exact setIntegral_congr measurableSet_Ici (fun _ ht => if_pos ht)
  unfold submitted
  dsimp only
  rw [Fin.sum_univ_two]
  norm_num [d]
  have a := e 0
  have b := e 1
  norm_num [bill,d] at a b
  rw [a,b]

theorem priceGold : (gold sys).value d splitService = 1 := by
  unfold gold WholeReference.model
  dsimp only
  rw [Fin.sum_univ_two]
  norm_num [d,splitService,
    integral_Ici_eq_integral_Ioi,integral_exp_neg_Ioi_zero]

theorem nn (y : GPlan sys) (hy : (submitted sys).feasible d y)
    (i : Fin 2) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ bill y i t := by
  have h := (((hy.2.2.2.1 i ()).2 t ht).2.1)
  exact mul_nonneg (Real.exp_pos _).le (Int.cast_nonneg.mpr (sub_nonneg.mpr h))

theorem finiteOne (y : GPlan sys) (hy : (submitted sys).feasible d y) :
    IntegrableOn (bill y 1) (Ici 0) := by
  have h : IntegrableOn (fun t => t * Real.exp (-t)) (Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    simpa using integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := 1) (by norm_num) le_rfl
  have hc : ContinuousOn (y.service 1 ()) (Ici 0) := (hy.2.1 1 ()).2.1
  have hme : AEMeasurable (y.service 1 ()) (volume.restrict (Ici 0)) :=
    hc.aemeasurable measurableSet_Ici
  have m : Measurable (fun z : ℤ => (z:ℝ)) := measurable_of_countable _
  have a : AEMeasurable (fun t : ℝ => ⌊y.service 1 () t⌋) (volume.restrict (Ici 0)) :=
    Int.measurable_floor.comp_aemeasurable hme
  have b : Measurable (fun t : ℝ => d.initial 1 () + ⌊t/2⌋) :=
    measurable_const.add (measurable_id.div_const (2:ℝ)).floor
  apply Integrable.mono' h
  · exact ((continuous_id.neg.rexp.measurable.aemeasurable).mul
      (m.comp_aemeasurable (b.aemeasurable.sub a))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have ht' : 0 ≤ t := ht
    rw [Real.norm_eq_abs,abs_of_nonneg (nn y hy 1 t ht'),mul_comm t]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have hl : 0 ≤ ⌊y.service 1 () t⌋ := ((hy.2.2.2.1 1 ()).2 t ht').1
    have hcast : (0:ℝ) ≤ (⌊y.service 1 () t⌋:ℝ) := Int.cast_nonneg.mpr hl
    have hf := Int.floor_le (t/2)
    norm_num [d]
    linarith

theorem lower (y : GPlan sys) (hy : (submitted sys).feasible d y) :
    Real.exp (-3) ≤ charge y 1 := by
  have inc : Ico (2:ℝ) 3 ⊆ Ici 0 := fun t ht => le_trans (by norm_num) ht.1
  have h := finiteOne y hy
  calc
    Real.exp (-3) = ∫ _ in Ico (2:ℝ) 3, Real.exp (-3) := by
      rw [setIntegral_const,Real.volume_Ico]
      norm_num
    _ ≤ ∫ t in Ico (2:ℝ) 3, bill y 1 t := by
      apply setIntegral_mono_on _ (h.mono_set inc) measurableSet_Ico
      · intro t ht
        have lt : ⌊y.service 1 () t⌋ < ⌊t/2⌋ := queueGap y hy t ht
        have pos : 1 ≤ d.initial 1 () + ⌊t/2⌋ - ⌊y.service 1 () t⌋ := by
          norm_num [d]; omega
        have ex : Real.exp (-3) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (neg_le_neg ht.2.le)
        exact ex.trans (le_mul_of_one_le_right (Real.exp_pos _).le (by exact_mod_cast pos))
      · exact integrableOn_const.mpr (Or.inr measure_Ico_lt_top)
    _ ≤ charge y 1 := by
      apply setIntegral_mono_set h _ inc.eventuallyLE
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      exact nn y hy _ _ ht

theorem strictGap (y : GPlan sys) (hy : (submitted sys).feasible d y) :
    (gold sys).value d splitService < Real.exp 1 ∧ Real.exp 1 ≤ (submitted sys).value d y := by
  rw [priceGold,price]
  have h0 : 0 ≤ charge y 0 := setIntegral_nonneg measurableSet_Ici (nn y hy 0)
  refine ⟨Real.one_lt_exp_iff.mpr zero_lt_one,?_⟩
  calc
    Real.exp 1 = Real.exp 4 * Real.exp (-3) := by rw [← Real.exp_add]; norm_num
    _ ≤ _ := le_add_of_nonneg_of_le h0 (mul_le_mul_of_nonneg_left (lower y hy) (Real.exp_pos _).le)

end BeforeArrival
open BeforeArrival
theorem effective : ¬PlanGraph.Equivalent (gold sys) (submitted sys) := by
  apply PlanGraph.refOnly (a := gold sys) (b := submitted sys) d splitService ok goldFeas
  rintro ⟨y,hy,obs,_⟩
  change y = splitService at obs
  subst y
  exact bad hy
end
#print axioms BeforeArrival.goldFeas
#print axioms BeforeArrival.bad
#print axioms BeforeArrival.queueGap
#print axioms BeforeArrival.strictGap
#print axioms effective

open BeforeArrival
theorem referenceGap :
    (gold sys).sense = .min ∧ (submitted sys).sense = .min ∧
    (gold sys).accepts d ∧ (gold sys).feasible d splitService ∧
    ∀ y, (submitted sys).feasible d y →
      (gold sys).value d splitService < (submitted sys).value d y := by
  refine ⟨rfl,rfl,ok,goldFeas,?_⟩
  intro y hy
  exact lt_of_lt_of_le (strictGap y hy).1 (strictGap y hy).2
#print axioms referenceGap
theorem checkedDifference : ¬ (∀ p, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) :=
  fun h => effective (h sys)
#print axioms checkedDifference
