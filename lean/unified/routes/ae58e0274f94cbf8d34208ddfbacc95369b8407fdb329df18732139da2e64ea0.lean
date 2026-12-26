import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.MeasureTheory.Measure.Stieltjes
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
-- import Mathlib.Tactic.LinearCombination
-- import Mathlib.MeasureTheory.Integral.SetIntegral
-- import Mathlib.MeasureTheory.Measure.Stieltjes
open MeasureTheory WholeReference
namespace Baseline
abbrev par : GParam := ()
def profile : Strategies where
  first := fun _ _ => Measure.dirac 0
  second := fun _ _ _ _ => Measure.dirac 0
  posterior := fun _ _ => 0

theorem integrable (f : ℝ → ℝ) : Integrable f (Measure.dirac (0:ℝ)) := by
  apply (integrable_const (f 0)).congr
  simp [Filter.EventuallyEq,ae_dirac_eq]

theorem risk (v : ℝ) : v * sale v 0 ≤ 0 := by
  unfold sale
  split
  · simp
  · split
    · next h => simpa using h.le
    · split
      · next h => simp [h]
      · simp

theorem next (i : Firm) (p q : ℝ) (w : Winner) (a : ℝ) :
    secondValue profile i p q w a = 0 := by
  simp [secondValue,returnAt,profile,integral_dirac,monopoly]

theorem reward (i : Firm) (c : Short) (v : ℝ) :
    firstReturn 0 profile i c v = v * sale v 0 := by
  have h (j : Firm) (c t : Short) (a b : ℝ) (w : Winner) :
      afterSale profile j c t a b w = 0 := by
    unfold afterSale
    simp [next]
  unfold firstReturn
  simp only [show ∀ j t, profile.first j t = Measure.dirac 0 from fun _ _ => rfl,
    integral_dirac,twoPeriods,h]
  ring

theorem profit (i : Firm) (c : Short) : interim 0 profile i c = 0 := by
  unfold interim
  rw [show profile.first i c = Measure.dirac 0 from rfl, integral_dirac,reward,zero_mul]

/-- All histories and all real price deviations, including unsupported
    first-round quotes, are compared. Either firm can still be the
    hypothetical constrained type when verifying the incentive test. -/
theorem equilibrium : (gold par).feasible 0 profile := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact ⟨fun _ _ => by simp [profile], fun _ _ _ _ => by simp [profile],
      fun _ _ _ _ => measurable_const⟩
  · intro i
    refine ⟨measurable_const,fun _ => ⟨le_rfl,zero_le_one⟩,?_⟩
    intro A hA
    simp [profile]
  · intro i p q w hw
    refine ⟨integrable _,?_⟩
    intro v
    have a : competition profile i q w = 1 := by simp [competition,profile]
    rw [a,next]
    simpa [returnAt,profile,integral_dirac] using risk v
  · exact fun _ _ _ _ _ _ _ => integrable _
  · intro i c
    refine ⟨integrable _,?_⟩
    intro v
    refine ⟨fun _ => integrable _,?_⟩
    rw [reward,profit]
    exact risk v

/-- The archived pooling branch explicitly requires a strictly
    interior prior. There is no candidate policy at this endpoint. -/
theorem absent (x : GPlan par) : ¬ (submitted par).feasible 0 x := by
  rintro ⟨_,_,_,_,_,_,_,pool,_⟩
  exact (lt_irrefl (0:ℝ)) (pool true true).1

theorem separation : (gold par).accepts 0 ∧
    (∃ x, (gold par).feasible 0 x ∧ ∀ i c, (gold par).value 0 x i c = 0) ∧
    ¬ ∃ y, (submitted par).feasible 0 y :=
  ⟨⟨le_rfl,zero_le_one⟩,⟨profile,equilibrium,profit⟩,fun ⟨y,h⟩ => absent y h⟩
end Baseline

namespace Pool
open Baseline
/-- Fix an off-path but support-compatible history. A firm deviating
    to the price 0 wins against the positive pooling price. -/
def test (i : Firm) (u v : ℝ) (w : Winner) : Prop :=
  (w = some i ∧ u = 0) ∨ (w = some (!i) ∧ v = 0)

def changeAtZero (s : Strategies) : Strategies where
  first := s.first
  posterior := fun i p => if p = 0 then 0 else s.posterior i p
  second := fun i p q w => if test i p q w then Measure.dirac 0 else s.second i p q w

theorem swap (i : Firm) (u v : ℝ) (w : Winner) :
    test (!i) v u w ↔ test i u v w := by simp [test,or_comm]

theorem meas (i : Firm) (w : Winner) :
    MeasurableSet {z : ℝ × ℝ | test i z.1 z.2 w} := by
  have a : MeasurableSet {z : ℝ × ℝ | z.1 = 0} := measurable_fst (measurableSet_singleton 0)
  have b : MeasurableSet {z : ℝ × ℝ | z.2 = 0} := measurable_snd (measurableSet_singleton 0)
  by_cases e : w = some i <;> by_cases f : w = some (!i)
  · have ne : some i ≠ some (!i) := by cases i <;> decide
    exact (ne (e.symm.trans f)).elim
  · simpa [test,e,f] using a
  · simpa [test,e,f] using b
  · simp [test,e,f]

variable {a : ℝ} {s : Strategies}
theorem prob (h : probabilityStrategies s) : probabilityStrategies (changeAtZero s) := by
  refine ⟨h.1,?_,?_⟩
  · intro i p q w
    by_cases t : test i p q w <;> simp [changeAtZero,t,h.2.1]
  · intro i w A hA
    have m : Measurable (fun z : ℝ × ℝ => if test i z.1 z.2 w then
        Measure.dirac (0:ℝ) A else s.second i z.1 z.2 w A) := Measurable.ite (meas i w)
      (measurable_const (a := Measure.dirac (0:ℝ) A)) (h.2.2 i w A hA)
    convert m using 1
    funext z
    by_cases e : test i z.1 z.2 w <;> simp [changeAtZero,e]

theorem bayes (ha : 0 < a) (first : ∀ i c, s.first i c = Measure.dirac a)
    (h : consistent a s) : consistent a (changeAtZero s) := by
  intro i
  refine ⟨Measurable.ite (measurableSet_singleton 0) measurable_const (h i).1,?_,?_⟩
  · intro p
    by_cases e : p = 0
    · simp [changeAtZero,e]
    · simpa [changeAtZero,e] using (h i).2.1 p
  · intro A hA
    have b := (h i).2.2 A hA
    simpa [changeAtZero,first,setIntegral_dirac,ne_of_gt ha] using b

theorem zeroReturn (i : Firm) (p q b : ℝ) (w : Winner)
    (h : test i p q w) (r : ℝ) :
    returnAt (changeAtZero s) i p q w b r = b*(r*sale r 0)+(1-b)*monopoly r := by
  have f := (swap i p q w).mpr h
  simp only [returnAt,changeAtZero,if_pos f,integral_dirac]

theorem zeroValue (i : Firm) (p q b : ℝ) (w : Winner)
    (h : test i p q w) :
    secondValue (changeAtZero s) i p q w b = 0 := by
  unfold secondValue
  have e : (changeAtZero s).second i p q w = Measure.dirac 0 := if_pos h
  rw [e,integral_dirac,zeroReturn _ _ _ _ _ h]
  simp [monopoly]

theorem unchanged (i : Firm) (p q : ℝ) (w : Winner)
    (h : ¬ test i p q w) (b : ℝ) :
    returnAt (changeAtZero s) i p q w b = returnAt s i p q w b := by
  have f : ¬ test (!i) q p w := mt (swap i p q w).mp h
  funext r
  simp only [returnAt,changeAtZero,if_neg f]

theorem cont (h : continuationOptimal s) : continuationOptimal (changeAtZero s) := by
  intro i p q w hw
  by_cases t : test i p q w
  · have e : (changeAtZero s).second i p q w = Measure.dirac 0 := if_pos t
    have r : competition (changeAtZero s) i q w = 1 := by
      by_cases f : w = some (!i)
      · have z : q = 0 := by
          rcases t with ⟨a,_⟩|⟨_,b⟩
          · cases i <;> simp_all
          · exact b
        simp [competition,changeAtZero,f,z]
      · simp [competition,f]
    dsimp only
    rw [r,e]
    refine ⟨Baseline.integrable _,?_⟩
    intro u
    rw [zeroReturn _ _ _ _ _ t,zeroValue _ _ _ _ _ t]
    simpa using risk u
  · have e : (changeAtZero s).second i p q w = s.second i p q w := if_neg t
    have r : competition (changeAtZero s) i q w = competition s i q w := by
      by_cases f : w = some (!i)
      · have z : q ≠ 0 := fun z => t (Or.inr ⟨f,z⟩)
        simp [competition,changeAtZero,f,z]
      · simp [competition,f]
    dsimp only
    rw [r]
    simp only [secondValue,e,unchanged i p q w t]
    exact h i p q w hw

theorem other (ha : 0 < a) (first : ∀ i c, s.first i c = Measure.dirac a)
    (i : Firm) (c : Short) (p : ℝ) (hp : p ≠ 0) :
    firstReturn a (changeAtZero s) i c p = firstReturn a s i c p := by
  have e (w : Winner) : ¬ test i p a w := by simp [test,hp,ne_of_gt ha]
  have law (w : Winner) : (changeAtZero s).second i p a w = s.second i p a w := if_neg (e w)
  have eq (t : Short) :
      twoPeriods (changeAtZero s) i c t p a = twoPeriods s i c t p a := by
    simp only [twoPeriods,afterSale,secondValue,law,fun w => unchanged (s:=s) i p a w (e w)]
  have f (j t) : (changeAtZero s).first j t = Measure.dirac a := first j t
  simp only [firstReturn,f,first,integral_dirac,eq]

theorem keepProfit (ha : 0 < a) (first : ∀ i c, s.first i c = Measure.dirac a)
    (i : Firm) (c : Short) :
    interim a (changeAtZero s) i c = interim a s i c := by
  have f : (changeAtZero s).first i c = Measure.dirac a := first i c
  rw [interim,interim,f,first,integral_dirac,integral_dirac,other ha first _ _ _ (ne_of_gt ha)]

theorem deviateZero (ha : 0 < a) (first : ∀ i c, s.first i c = Measure.dirac a)
    (i : Firm) (c : Short) :
    firstReturn a (changeAtZero s) i c 0 = 0 := by
  have f (j t) : (changeAtZero s).first j t = Measure.dirac a := first j t
  have t : test i 0 a (some i) := Or.inl ⟨rfl,rfl⟩
  have h (r : Short) : twoPeriods (changeAtZero s) i c r 0 a = 0 := by
    have e (u : ℝ) : secondValue (changeAtZero s) i 0 a (some i) u = 0 :=
      zeroValue i 0 a u (some i) t
    have lose : sale a 0 = 0 := by
      unfold sale
      split <;> simp [not_lt_of_ge ha.le,ne_of_gt ha]
    have win : sale 0 a = 1 := by simp [sale,ha]
    simp [twoPeriods,win,lose,afterSale,e]
  simp only [firstReturn,f,integral_dirac,h,mul_zero,add_zero]

theorem nonnegative (ha : 0 < a) (first : ∀ i c, s.first i c = Measure.dirac a)
    (h : (gold par).feasible a s) (i : Firm) (c : Short) :
    0 ≤ interim a s i c := by
  have win : sale 0 a = 1 := by simp [sale,ha]
  have lose : sale a 0 = 0 := by
    unfold sale
    split <;> simp [not_lt_of_ge ha.le,ne_of_gt ha]
  have hs : supportHistory i 0 a (some i) := by simp [supportHistory,win]
  have r := (h.2.2.1 i 0 a (some i) hs).2 0
  have ne : some i ≠ some (!i) := by cases i <;> decide
  have b : 0 ≤ secondValue s i 0 a (some i) 1 := by
    simpa [competition,ne,returnAt,monopoly] using r
  refine le_trans ?_ (((h.2.2.2.2 i c).2 0).2)
  have e (t : Short) : twoPeriods s i c t 0 a =
      if c then 0 else secondValue s i 0 a (some i) 1 := by
    cases c <;> simp [twoPeriods,afterSale,win,lose,ne]
  simp only [firstReturn,first,integral_dirac,e]
  cases c <;> norm_num
  <;> nlinarith

theorem integrableAt (v : ℝ) (f : ℝ → ℝ) : Integrable f (Measure.dirac v) := by
  apply (integrable_const (f v)).congr
  simp [Filter.EventuallyEq,ae_dirac_eq]

theorem valid (ha : 0 < a) (first : ∀ i c, s.first i c = Measure.dirac a)
    (h : (gold par).feasible a s) : (gold par).feasible a (changeAtZero s) := by
  refine ⟨prob h.1,bayes ha first h.2.1,cont h.2.2.1,?_,?_⟩
  · intro i p q w b hw hb
    by_cases t : test i p q w
    · rw [show (changeAtZero s).second i p q w = Measure.dirac 0 from if_pos t]
      exact Baseline.integrable _
    · rw [show (changeAtZero s).second i p q w = s.second i p q w from if_neg t,
        unchanged i p q w t]
      exact h.2.2.2.1 i p q w b hw hb
  · intro i c
    have f (j t) : (changeAtZero s).first j t = Measure.dirac a := first j t
    refine ⟨by rw [f]; exact integrableAt a _,?_⟩
    intro p
    refine ⟨fun t => by rw [f]; exact integrableAt a _,?_⟩
    rw [keepProfit ha first]
    by_cases hz : p = 0
    · rw [hz,deviateZero ha first]
      exact nonnegative ha first h i c
    · rw [other ha first _ _ _ hz]
      exact ((h.2.2.2.2 i c).2 p).2

theorem excluded (ha : 0 < a) (x : Strategies) :
    ¬ (submitted par).feasible a (changeAtZero x) := by
  rintro ⟨_,_,_,_,_,_,_,_,_,saleHistory,_⟩
  have v := saleHistory true 0 a (some true)
  have k := (v ⟨Or.inr (Or.inl ⟨rfl,ha.le,zero_le_one⟩),by decide⟩).1
  simp [changeAtZero] at k

/-- For any submitted pooling prior admitting an equilibrium in the
    reference, the latter has a feasible assessment outside the submitted
    branch. Both price-contingent second-round decisions and posterior
    differ at a possible winning quote. No prior endpoint is used. -/
theorem interior (ha : 0 < a) (h : ∃ x, (gold par).feasible a x) :
    ∃ y, (gold par).feasible a y ∧ ¬ (submitted par).feasible a y := by
  obtain ⟨x,hx⟩ := h
  by_cases hs : (submitted par).feasible a x
  · obtain ⟨_,_,_,_,_,_,_,pool,_⟩ := hs
    have f := fun i c => (pool i c).2.2.1
    exact ⟨changeAtZero x,valid ha f hx,excluded ha x⟩
  · exact ⟨x,hx,hs⟩

theorem notZero (ha : 0 < a) (x : Strategies) (hx : (submitted par).feasible a x) :
    x.second true 0 a (some true) ≠ Measure.dirac 0 := by
  intro zero
  obtain ⟨_,_,_,cdf,_,_,_,_,_,saleHistory,_⟩ := hx
  have v := saleHistory true 0 a (some true)
  have t := v ⟨Or.inr (Or.inl ⟨rfl,ha.le,zero_le_one⟩),by decide⟩
  have e := (cdf true 0 a (some true) 0
    ⟨Or.inr (Or.inl ⟨rfl,ha.le,zero_le_one⟩),by decide,t.1,t.2.1⟩).1
  have hs : 0 < x.posterior true 0 := t.1
  simp [zero,hs,Measure.dirac_apply,Set.indicator] at e

/-- Price kernels, not just the auxiliary Bayes posterior, differ on
    this permissible history with positive prior. -/
theorem secondDecision (ha : 0 < a) (first : ∀ i c, s.first i c = Measure.dirac a)
    (h : (gold par).feasible a s) :
    supportHistory true 0 a (some true) ∧
    ∃ y : Strategies, (gold par).feasible a y ∧ y.first = s.first ∧
      interim a y = interim a s ∧
      ∀ x : Strategies, (submitted par).feasible a x →
        x.second true 0 a (some true) ≠ y.second true 0 a (some true) := by
  refine ⟨by norm_num [supportHistory,sale,ha],
    changeAtZero s,valid ha first h,rfl,?_,?_⟩
  · funext i c
    exact keepProfit ha first i c
  · intro x hx
    have e : (changeAtZero s).second true 0 a (some true) = Measure.dirac 0 :=
      if_pos (Or.inl ⟨rfl,rfl⟩)
    rw [e]
    exact notZero ha x hx
/-- For every strictly interior prior admitting a feasible assessment
    on either side, the two sets of assessment plans differ regardless
    of how a feasibility score or profit coordinates are reported. -/
theorem interiorGraph (ha : 0 < a) (hb : a < 1)
    (nonempty : (∃ x, (gold par).feasible a x) ∨ (∃ y, (submitted par).feasible a y)) :
    ¬ ∀ x : Strategies, (gold par).feasible a x ↔ (submitted par).feasible a x := by
  intro same
  have g : ∃ x, (gold par).feasible a x := nonempty.elim id
    (fun ⟨y,hy⟩ => ⟨y,(same y).mpr hy⟩)
  obtain ⟨y,hy,bad⟩ := interior ha g
  exact bad ((same y).mp hy)
end Pool

/-- Endpoint separation of the public full-prior model. It says
    nothing adverse about the ten interior pooling instances. -/
theorem zeroCase : ¬ PlanGraph.Equivalent (gold Baseline.par) (submitted Baseline.par) := by
  refine PlanGraph.refOnly 0 Baseline.profile Baseline.separation.1 Baseline.equilibrium ?_
  rintro ⟨y,hy,_,_⟩
  exact Baseline.absent y hy

namespace Interior
open Set Filter Function
open scoped ENNReal Topology
abbrev Prior := {r : ℝ // 0 < r ∧ r < 1}
variable (a : Prior)
def clip (v : ℝ) := max a.val (min v 1)
def cdf (v : ℝ) := (1-a.val/clip a v)/(1-a.val)
theorem clipPos (v : ℝ) : 0 < clip a v := lt_of_lt_of_le a.property.1 (le_max_left _ _)
theorem cdfMono : Monotone (cdf a) := by
  intro x y e
  exact div_le_div_of_nonneg_right (sub_le_sub_left (div_le_div_of_nonneg_left a.property.1.le
    (clipPos a x) (max_le_max le_rfl (min_le_min e le_rfl))) _) (sub_nonneg.mpr a.property.2.le)
theorem cdfCont : Continuous (cdf a) :=
  (continuous_const.sub (continuous_const.div (continuous_const.max (continuous_id.min continuous_const))
    (fun v => (clipPos a v).ne'))).div_const _
def distribution : StieltjesFunction := ⟨cdf a,cdfMono a,fun _ => (cdfCont a).continuousWithinAt⟩
def seller := (distribution a).measure
def buyer := ENNReal.ofReal (1-a.val) • seller a + ENNReal.ofReal a.val • Measure.dirac (1:ℝ)
theorem cdfLow (v : ℝ) (h : v ≤ a.val) : distribution a v = 0 := by
  change cdf a v = 0
  simp [cdf,clip,max_eq_left ((min_le_left v 1).trans h),div_self a.property.1.ne']
theorem cdfHigh (v : ℝ) (h : 1 ≤ v) : distribution a v = 1 := by
  change cdf a v = 1
  simp [cdf,clip,min_eq_right h,max_eq_right a.property.2.le,div_self (sub_pos.mpr a.property.2).ne']
theorem atLeft : Tendsto (distribution a) atBot (𝓝 0) :=
  tendsto_const_nhds.congr' (by filter_upwards [eventually_le_atBot a.val] with t ht;exact (cdfLow a t ht).symm)
theorem atRight : Tendsto (distribution a) atTop (𝓝 1) :=
  tendsto_const_nhds.congr' (by filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht;exact (cdfHigh a t ht).symm)
instance soldProb : IsProbabilityMeasure (seller a) := by
  constructor
  rw [seller,StieltjesFunction.measure_univ _ (atLeft a) (atRight a)]
  norm_num
instance buyProb : IsProbabilityMeasure (buyer a) := by
  constructor
  simp only [buyer,Measure.add_apply,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr a.property.2.le) a.property.1.le,sub_add_cancel, ENNReal.ofReal_one]
theorem left (x : ℝ) : leftLim (distribution a) x = distribution a x := by
  apply leftLim_eq_of_tendsto (by exact NeBot.ne inferInstance)
  exact (cdfCont a).continuousAt.continuousWithinAt
theorem supported : ∀ᵐ x ∂seller a, a.val ≤ x ∧ x < 1 := by
  have l : seller a (Iic a.val) = 0 := by
    rw [seller,StieltjesFunction.measure_Iic _ (atLeft a),cdfLow a _ le_rfl]
    norm_num
  have h : seller a (Ici 1) = 0 := by
    rw [seller,StieltjesFunction.measure_Ici _ (atRight a),left,cdfHigh a _ le_rfl]
    norm_num
  rw [ae_iff]
  refine measure_mono_null (t:=Iic a.val ∪ Ici (1:ℝ)) ?_ (measure_union_null l h)
  intro x hx
  simp only [mem_setOf_eq,not_and] at hx
  exact (le_total x a.val).imp_right (fun y => not_lt.mp (hx y))
theorem saleInt (x : ℝ) :
    Integrable (fun y => x * sale x y) (seller a) ∧
    (∫ y, x * sale x y ∂seller a) = if x > 1 then 0 else (1-distribution a x)*x := by
  by_cases h : x > 1
  · simp [h,sale]
  have null : seller a {x} = 0 := by
    rw [seller,StieltjesFunction.measure_singleton,left]
    norm_num
  have g : (fun y => x * sale x y) =ᵐ[seller a] (Ici x).indicator (fun _ => x) := by
    have ne : ∀ᵐ y ∂seller a, y ≠ x := by
      rw [ae_iff]
      simpa using null
    filter_upwards [ne] with y hy
    rcases lt_or_gt_of_ne hy with e|e
    · simp [sale,h,not_lt.mpr e.le,hy.symm,Set.indicator_of_not_mem (show y ∉ Ici x from not_le.mpr e)]
    · simp [sale,h,e,Set.indicator_of_mem (show y ∈ Ici x from e.le)]
  refine ⟨((integrable_const _).indicator measurableSet_Ici).congr g.symm,?_⟩
  rw [integral_congr_ae g,integral_indicator_const _ measurableSet_Ici,if_neg h,seller,
    StieltjesFunction.measure_Ici _ (atRight a),left,ENNReal.toReal_ofReal,smul_eq_mul]
  exact sub_nonneg.mpr ((cdfMono a (not_lt.mp h)).trans (cdfHigh a _ le_rfl).le)
theorem buySale (x : ℝ) :
    (∫ y, x * sale x y ∂buyer a) =
       (1-a.val)*(if x > 1 then 0 else (1-distribution a x)*x)+a.val*(x*sale x 1) := by
  rw [buyer,integral_add_measure ((saleInt a x).1.smul_measure ENNReal.ofReal_ne_top)
    ((Pool.integrableAt 1 _).smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,
    integral_smul_measure,integral_dirac,(saleInt a x).2,
    ENNReal.toReal_ofReal (sub_nonneg.mpr a.property.2.le),
    ENNReal.toReal_ofReal a.property.1.le,smul_eq_mul,smul_eq_mul]

def gain (rival : Measure ℝ) (b x : ℝ) :=
  b*(∫ y, x*sale x y ∂rival)+(1-b)*monopoly x
def amount (own rival : Measure ℝ) (b : ℝ) := ∫ x, gain rival b x ∂own
theorem interiorValue (x : ℝ) (h : a.val ≤ x) (hx : x ≤ 1) :
    (1-a.val)*((1-distribution a x)*x) = a.val - a.val*x := by
  have u := (a.property.1.trans_le h).ne'
  have v := (sub_pos.mpr a.property.2).ne'
  change (1-a.val)*((1-cdf a x)*x) = _
  rw [cdf,clip,min_eq_left hx,max_eq_right h]
  field_simp
  ring
theorem bought (x : ℝ) (h : a.val ≤ x) (hx : x ≤ 1) :
    gain (seller a) (1-a.val) x = a.val := by
  rw [gain,(saleInt a x).2,if_neg (not_lt.mpr hx),monopoly,if_pos hx,interiorValue a x h hx]
  ring
theorem sold (x : ℝ) (h : a.val ≤ x) (hx : x < 1) :
    gain (buyer a) 1 x = a.val := by
  rw [gain,buySale,if_neg (not_lt.mpr hx.le),interiorValue a x h hx.le,sale,if_neg (not_lt.mpr hx.le),if_pos hx]
  ring
theorem buyerBest (x : ℝ) : gain (seller a) (1-a.val) x ≤ a.val := by
  by_cases hx : 1 < x
  · simp [gain,(saleInt a x).2,hx,monopoly,hx.not_le,a.property.1.le]
  rcases lt_or_ge x a.val with h|h
  · rw [gain,(saleInt a x).2,if_neg hx,monopoly,if_pos (not_lt.mp hx),cdfLow _ _ h.le]
    linarith
  · exact (bought a x h (not_lt.mp hx)).le
theorem sellerBest (x : ℝ) : gain (buyer a) 1 x ≤ a.val := by
  rcases lt_trichotomy x 1 with hx|rfl|hx
  · rcases lt_or_ge x a.val with h|h
    · rw [gain,buySale,if_neg (not_lt.mpr hx.le),sale,if_neg (not_lt.mpr hx.le),if_pos hx,cdfLow _ _ h.le]
      linarith
    · exact (sold a x h hx).le
  · rw [gain,buySale]
    norm_num [cdfHigh a _ le_rfl,sale]
    linarith [a.property.1]
  · rw [gain,buySale]
    simp [sale,hx,a.property.1.le]
theorem buySupport : ∀ᵐ x ∂buyer a, a.val ≤ x ∧ x ≤ 1 := by
  rw [buyer,ae_add_measure_iff]
  constructor
  · exact ae_smul_measure (by filter_upwards [supported a] with x hx; exact ⟨hx.1,hx.2.le⟩) _
  · exact ae_smul_measure (by simp [ae_dirac_eq,a.property.2.le]) _
theorem buyValue : amount (buyer a) (seller a) (1-a.val) = a.val := by
  have h : gain (seller a) (1-a.val) =ᵐ[buyer a] (fun _ => a.val) := by
    filter_upwards [buySupport a] with x hx
    exact bought a x hx.1 hx.2
  rw [amount,integral_congr_ae h,integral_const]
  simp
theorem sellValue : amount (seller a) (buyer a) 1 = a.val := by
  have h : gain (buyer a) 1 =ᵐ[seller a] (fun _ => a.val) := by
    filter_upwards [supported a] with x hx
    exact sold a x hx.1 hx.2
  rw [amount,integral_congr_ae h,integral_const]
  simp
theorem affordable {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : ∀ᵐ x ∂μ, a.val ≤ x ∧ x ≤ 1) : Integrable monopoly μ := by
  apply (integrable_const (μ:=μ) (1:ℝ)).mono'
  · exact (measurable_id.ite (measurableSet_le measurable_id measurable_const) measurable_const).aestronglyMeasurable
  filter_upwards [h] with x hx
  rw [monopoly,if_pos hx.2,Real.norm_eq_abs,abs_of_nonneg (a.property.1.trans_le hx.1).le]
  exact hx.2

theorem buyFinite (b : ℝ) : Integrable (gain (seller a) b) (buyer a) := by
  have k := affordable a (buySupport a)
  have q := (((integrable_const (μ:=buyer a) a.val).sub (k.const_mul a.val)).div_const (1-a.val)).const_mul b
  apply (q.add (k.const_mul (1-b))).congr
  filter_upwards [buySupport a] with x hx
  have e := (eq_div_iff (sub_pos.mpr a.property.2).ne').mpr
    ((mul_comm ((1-distribution a x)*x) _).trans (interiorValue a x hx.1 hx.2))
  simp [gain,(saleInt a x).2,(not_lt.mpr hx.2),e,monopoly,hx.2]
theorem sellFinite (b : ℝ) : Integrable (gain (buyer a) b) (seller a) := by
  have k := affordable a (μ:=seller a) (by filter_upwards [supported a] with x h; exact ⟨h.1,h.2.le⟩)
  apply ((integrable_const (b*a.val)).add (k.const_mul (1-b))).congr
  filter_upwards [supported a] with x hx
  have e := sold a x hx.1 hx.2
  simp only [gain,one_mul,sub_self,zero_mul,add_zero] at e
  simp [gain,e]

theorem linear (c : ℝ) (f : ℝ → ℝ) (μ : Measure ℝ) :
    (∫ x, c * f x ∂μ) = c*(∫ x, f x ∂μ) := integral_smul c f
theorem averaged : a.val * amount (buyer a) (seller a) 0 +
    (1-a.val) * amount (buyer a) (seller a) 1 = a.val := by
  have h : amount (buyer a) (seller a) (1-a.val) =
      ∫ x, a.val * gain (seller a) 0 x+(1-a.val)*gain (seller a) 1 x ∂buyer a := by
    apply integral_congr_ae
    filter_upwards with x
    unfold gain
    ring
  rw [integral_add ((buyFinite a 0).const_mul _) ((buyFinite a 1).const_mul _),
    linear,linear,buyValue] at h
  exact h.symm

def low : Prior := ⟨a.val/2, by constructor <;> linarith [a.property.1,a.property.2]⟩
def belief (x : ℝ) := if x < a.val then low a else a

/-- The left-side posterior is strictly positive and dissuades a price cut.
    At and above the on-path quote it equals the prior. -/
def assessment : Strategies where
  first := fun _ _ => Measure.dirac a.val
  posterior := fun _ z => (belief a z).val
  second := fun i x y w => match w with
    | none => Measure.dirac 0
    | some j => if j=i then seller (belief a x) else buyer (belief a y)

theorem measurableBranch {β : Type} [MeasurableSpace β] {γ : Type} [MeasurableSpace γ]
    {z : γ → ℝ} (hz : Measurable z) (f : Prior → β) : Measurable (fun v => f (belief a (z v))) := by
  have e : (fun v => f (belief a (z v))) = (fun v => if z v < a.val then f (low a) else f a) := by
    funext v
    unfold belief
    split <;> rfl
  rw [e]
  exact Measurable.ite (measurableSet_lt hz measurable_const) measurable_const measurable_const
theorem kernels : probabilityStrategies (assessment a) := by
  refine ⟨fun _ _ => by simp [assessment],?_,?_⟩
  · intro i p q w
    cases w with
    | none => simp [assessment]
    | some j =>
      change (if j=i then seller (belief a p) else buyer (belief a q)) univ = _
      split <;> exact measure_univ
  · intro i w A _
    cases w with
    | none => exact measurable_const
    | some j =>
      by_cases h : j=i
      · simp only [assessment,if_pos h]
        exact measurableBranch a measurable_fst (fun v => seller v A)
      · simp only [assessment,if_neg h]
        exact measurableBranch a measurable_snd (fun v => buyer v A)
theorem beliefs : consistent a.val (assessment a) := by
  intro i
  refine ⟨measurableBranch a measurable_id (fun v => v.val),
     fun p => ⟨(belief a p).property.1.le,(belief a p).property.2.le⟩,?_⟩
  intro A hA
  by_cases h : a.val ∈ A <;> simp [assessment,setIntegral_dirac,Measure.dirac_apply,hA,h,Set.indicator,belief] <;> ring

theorem noWinner (i : Firm) (x y b : ℝ) :
    secondValue (assessment a) i x y none b = 0 := by
  simp [secondValue,returnAt,assessment,integral_dirac,monopoly]
theorem won (i : Firm) (x y b : ℝ) :
    secondValue (assessment a) i x y (some i) b =
      amount (seller (belief a x)) (buyer (belief a x)) b := by
  cases i <;> simp [assessment,secondValue,returnAt,amount,gain]
theorem lost (i : Firm) (x y b : ℝ) :
    secondValue (assessment a) i x y (some (!i)) b =
      amount (buyer (belief a y)) (seller (belief a y)) b := by
  cases i <;> simp [assessment,secondValue,returnAt,amount,gain]

theorem finite (i : Firm) (x y : ℝ) (w : Winner) (b : ℝ) :
    Integrable (returnAt (assessment a) i x y w b) ((assessment a).second i x y w) := by
  cases w with
  | none => exact Pool.integrableAt _ _
  | some j =>
    cases i <;> cases j <;> simp [assessment,returnAt]
    all_goals first | exact sellFinite (belief a x) b | exact buyFinite (belief a y) b

theorem best : continuationOptimal (assessment a) := by
  intro i p q w _
  refine ⟨finite _ _ _ _ _ _,?_⟩
  intro v
  cases w with
  | none =>
    rw [noWinner]
    simpa [competition,returnAt,assessment,integral_dirac] using Baseline.risk v
  | some j =>
    cases i <;> cases j <;> simp [competition,returnAt,assessment,secondValue]
    all_goals first
      | simpa [amount,gain] using (sellerBest (belief a p) v).trans_eq (sellValue (belief a p)).symm
      | simpa [amount,gain] using (buyerBest (belief a q) v).trans_eq (buyValue (belief a q)).symm

def earnings (c : Short) := if c then a.val else 3*a.val/2
theorem firstWin (i : Firm) (c t : Short) (x : ℝ) :
    afterSale (assessment a) i c t x a.val (some i) =
      if c then 0 else (belief a x).val := by
  cases i <;> cases c <;> cases t <;> simp [afterSale,won,sellValue]
theorem firstLoss (i : Firm) (c t : Short) (x : ℝ) :
    afterSale (assessment a) i c t x a.val (some (!i)) =
      amount (buyer a) (seller a) (if t then 0 else 1) := by
  have b : belief a a.val = a := by simp [belief]
  unfold afterSale
  have ni : some (!i) ≠ some i := by cases i <;> decide
  simp [ni,lost,b]
theorem initial (i : Firm) (c : Short) (x : ℝ) :
    firstReturn a.val (assessment a) i c x =
    sale x a.val * (x+(if c then 0 else (belief a x).val)) + sale a.val x * a.val := by
  have n (c t : Short) : afterSale (assessment a) i c t x a.val none = 0 := by
    simp [afterSale,noWinner]
  have h (j : Firm) (c : Short) : (assessment a).first j c = Measure.dirac a.val := rfl
  simp only [firstReturn,h,integral_dirac,twoPeriods,firstWin,firstLoss,n,if_true,if_false,
    Bool.false_eq_true]
  linear_combination sale a.val x * averaged a

theorem onPath (i : Firm) (c : Short) :
    firstReturn a.val (assessment a) i c a.val = earnings a c := by
  rw [initial]
  have h := a.property.2
  cases c <;> simp [earnings,belief,sale,not_lt.mpr h.le] <;> ring
theorem profit (i : Firm) (c : Short) :
    interim a.val (assessment a) i c = earnings a c := by
  rw [interim,show (assessment a).first i c = Measure.dirac a.val from rfl,integral_dirac,onPath]
theorem incentive (i : Firm) (c : Short) (x : ℝ) :
    firstReturn a.val (assessment a) i c x ≤ interim a.val (assessment a) i c := by
  rw [profit]
  rcases lt_trichotomy x a.val with h|rfl|h
  · have v := h.trans a.property.2
    rw [initial]
    cases c <;> simp [sale,h,not_lt.mpr v.le,not_lt.mpr a.property.2.le,not_lt.mpr h.le,h.ne.symm,
      earnings,belief,low] <;> linarith
  · exact (onPath _ _ _).le
  · have w : sale x a.val = 0 := by
      unfold sale
      split <;> simp [not_lt.mpr h.le,h.ne.symm]
    rw [initial,w]
    cases c <;> simp [sale,h,not_lt.mpr a.property.2.le,earnings] <;> linarith [a.property.1]
theorem equilibrium : (gold Baseline.par).feasible a.val (assessment a) := by
  refine ⟨kernels a,beliefs a,best a,fun i x y w b _ _ => finite a i x y w b,?_⟩
  intro i c
  exact ⟨Pool.integrableAt _ _,fun x => ⟨fun _ => Pool.integrableAt _ _,incentive a i c x⟩⟩

def f (μ : Measure ℝ) (x : ℝ) := (μ (Iic x)).toReal
def fm (μ : Measure ℝ) (x : ℝ) := (μ (Iio x)).toReal
def stage (μ : Measure ℝ) (u x : ℝ) :=
  if x ≤ 1 then x*(u+(1-u)*((1-f μ x)+(f μ x-fm μ x)/2)) else 0
theorem cdfEarn (μ : Measure ℝ) [IsProbabilityMeasure μ] (u x : ℝ) :
    stage μ u x = gain μ (1-u) x := by
  by_cases h : x ≤ 1
  · have formula : (fun y => x * sale x y) =
        fun y => (Ioi x).indicator (fun _ => x) y + ({x}:Set ℝ).indicator (fun _ => x/2) y := by
      funext y
      rcases lt_trichotomy x y with e|rfl|e
      · simp [sale,e,h.not_lt,Set.indicator,e.ne.symm]
      · simp [sale,h.not_lt,Set.indicator];ring
      · simp [sale,h.not_lt,Set.indicator,e.ne,e.ne.symm,not_lt.mpr e.le]
    have a₀ : (μ (Ioi x)).toReal = 1-f μ x := by
      rw [← compl_Iic,measure_compl measurableSet_Iic (measure_ne_top _ _),measure_univ,
        ENNReal.toReal_sub_of_le (prob_le_one) (by simp), ENNReal.one_toReal]
      rfl
    have a₁ : (μ {x}).toReal = f μ x - fm μ x := by
      have e : ({x}:Set ℝ) = Iic x \ Iio x := by
        ext y
        simp only [mem_singleton_iff,mem_diff,mem_Iic,mem_Iio,not_lt]
        constructor
        · rintro rfl
          exact ⟨le_rfl,le_rfl⟩
        · exact fun k => le_antisymm k.1 k.2
      have sub : Iio x ⊆ Iic x := fun y hy => (show y < x from hy).le
      rw [e,measure_diff sub measurableSet_Iio (measure_ne_top _ _),
        ENNReal.toReal_sub_of_le (measure_mono sub) (measure_ne_top _ _)]
      rfl
    rw [stage,if_pos h,gain,formula,integral_add
        ((integrable_const _).indicator measurableSet_Ioi)
        ((integrable_const _).indicator (measurableSet_singleton x)),
      integral_indicator_const _ measurableSet_Ioi,
      integral_indicator_const _ (measurableSet_singleton x),smul_eq_mul,smul_eq_mul,
      monopoly,if_pos h,a₀,a₁]
    ring
  · simp [stage,h,gain,monopoly,sale,not_le.mp h]

theorem sellerFunction (z : ℝ) : f (seller a) z =
    if z < a.val then 0 else if z < 1 then 1-a.val*(1-z)/((1-a.val)*z) else 1 := by
  rw [f,seller,StieltjesFunction.measure_Iic _ (atLeft a),sub_zero,
    ENNReal.toReal_ofReal (by rw [← cdfLow a _ (min_le_right z a.val)];exact cdfMono a (min_le_left _ _))]
  split
  · exact cdfLow a z (by exact le_of_lt (by assumption))
  · rename_i hz
    split
    · rename_i h
      have u := (a.property.1.trans_le (not_lt.mp hz)).ne'
      have v := (sub_pos.mpr a.property.2).ne'
      change cdf a z = _
      rw [cdf,clip,min_eq_left h.le,max_eq_right (not_lt.mp hz)]
      field_simp
      ring
    · exact cdfHigh a z (not_lt.mp (by assumption))

theorem buyerFunction (z : ℝ) : f (buyer a) z =
    if z < a.val then 0 else if z < 1 then 1-a.val/z else 1 := by
  have e : f (buyer a) z = (1-a.val)*f (seller a) z + a.val*f (Measure.dirac (1:ℝ)) z := by
    unfold f
    rw [buyer,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)), ENNReal.toReal_mul,ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (sub_nonneg.mpr a.property.2.le),ENNReal.toReal_ofReal a.property.1.le]
  rw [e,sellerFunction]
  by_cases h : z < 1
  · simp only [f,Measure.dirac_apply,Set.indicator,mem_Iic,if_neg (not_le.mpr h),ENNReal.zero_toReal,if_pos h]
    split
    · ring
    · rename_i hz
      have u := (a.property.1.trans_le (not_lt.mp hz)).ne'
      have v := (sub_pos.mpr a.property.2).ne'
      field_simp
      ring
  · simp [f,h,not_lt.mpr (a.property.2.le.trans (not_lt.mp h)),Measure.dirac_apply,Set.indicator,not_lt.mp h]
theorem atom :
    fm (seller a) 1 = 1 ∧ fm (buyer a) 1 = 1-a.val := by
  have l : seller a (Iio 1) = 1 := by
    have h : seller a (Ici 1) = 0 := by
      rw [seller,StieltjesFunction.measure_Ici _ (atRight a),left,cdfHigh a _ le_rfl]
      norm_num
    rw [← compl_Ici,measure_compl measurableSet_Ici (measure_ne_top _ _),measure_univ,h,tsub_zero]
  simp [fm,buyer,l,Measure.dirac_apply,Set.indicator,ENNReal.toReal_ofReal (sub_nonneg.mpr a.property.2.le)]

theorem soldStage :
    stage (buyer a) 0 1 = a.val/2 ∧
    (∫ x, stage (buyer a) 0 x ∂seller a) = a.val := by
  constructor
  · rw [cdfEarn,sub_zero,gain,buySale]
    norm_num [cdfHigh a _ le_rfl,sale]
    ring
  · simp only [cdfEarn,sub_zero]
    exact sellValue a
theorem boughtStage :
    stage (seller a) a.val 1 = a.val ∧
    (∫ x, stage (seller a) a.val x ∂buyer a) = a.val := by
  constructor
  · rw [cdfEarn]
    exact bought a 1 a.property.2.le le_rfl
  · simp only [cdfEarn]
    exact buyValue a

theorem stageCheck (i : Firm) (p q : ℝ) (w : Winner) (z : ℝ) :
    let b := if w=some (!i) then (if w=some i then (assessment a).posterior i p
                 else (assessment a).posterior (!i) q) else 0
    stage ((assessment a).second (!i) q p w) b z ≤
       ∫ x, stage ((assessment a).second (!i) q p w) b x ∂(assessment a).second i p q w := by
  dsimp only
  cases w with
  | none =>
    have no : (none:Winner) ≠ some (!i) := by simp
    simp only [assessment,no,if_false,cdfEarn,sub_zero,integral_dirac]
    simpa [gain,integral_dirac] using Baseline.risk z
  | some j =>
    cases i <;> cases j <;> simp only [assessment,Bool.not_false,Bool.not_true,Option.some.injEq,
      Bool.false_eq_true,Bool.true_eq_false_eq_False,if_false,if_true,cdfEarn,sub_zero]
    all_goals first
      | exact (sellerBest (belief a p) z).trans_eq (sellValue (belief a p)).symm
      | exact (buyerBest (belief a q) z).trans_eq (buyValue (belief a q)).symm

set_option maxHeartbeats 2200000 in
theorem typed : (submitted Baseline.par).feasible a.val (assessment a) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i c
    refine ⟨⟨(kernels a).1 i c⟩,fun p q w _ => ⟨(kernels a).2.1 i p q w⟩,(beliefs a i).1,?_⟩
    intro w
    cases w with
    | none => exact measurable_const
    | some j =>
      by_cases h : j=i
      · simp only [assessment,if_pos h]
        exact measurableBranch a measurable_fst seller
      · simp only [assessment,if_neg h]
        exact measurableBranch a measurable_snd buyer
  · intro i p
    exact ⟨(beliefs a i).2.1 p,by simp [assessment,belief]⟩
  · intro i p q w _ z
    exact stageCheck a i p q w z
  · intro i p q w z h
    obtain ⟨_,ne,_⟩ := h
    cases w with
    | none => exact (ne rfl).elim
    | some j =>
      cases i <;> cases j <;> simp only [assessment,Bool.not_false,Bool.not_true,
        Option.some.injEq,Bool.false_eq_true,Bool.true_eq_false_eq_False,if_false,if_true]
      all_goals first
        | exact ⟨sellerFunction (belief a p) z,buyerFunction (belief a p) z⟩
        | exact ⟨sellerFunction (belief a q) z,buyerFunction (belief a q) z⟩
  · intro i p q w h
    obtain ⟨_,ne,_⟩ := h
    cases w with
    | none => exact (ne rfl).elim
    | some j =>
      cases i <;> cases j <;> simp only [assessment,Bool.not_false,Bool.not_true,
        Option.some.injEq,Bool.false_eq_true,Bool.true_eq_false_eq_False,if_false,if_true]
      all_goals first
        | exact ⟨(atom (belief a p)).1,(atom (belief a p)).2,soldStage (belief a p)⟩
        | exact ⟨(atom (belief a q)).1,(atom (belief a q)).2,boughtStage (belief a q)⟩
  · intro i c x
    by_cases h : x < a.val
    · cases c <;> simp [assessment,belief,h,low] <;> linarith
    · cases c <;> simp [h] <;> split <;> linarith [a.property.1]
  · intro i
    norm_num
    refine ⟨a.property.2.le,?_,?_⟩ <;> nlinarith [a.property.1,a.property.2]
  · intro i c
    refine ⟨a.property.1,a.property.2,rfl,by simp [assessment,belief],?_⟩
    norm_num
    ring
  · intro i p q w
    refine ⟨rfl,?_,?_⟩
    · intro _
      cases i <;> cases w with
      | none => rfl
      | some j => cases j <;> rfl
    · rintro ⟨rfl,_⟩
      rfl
  · intro i p q w _
    by_cases h : w = some i
    · simp only [if_pos h]
      exact ⟨(belief a p).property.1,(belief a p).property.2,by rintro rfl;simp [assessment,belief]⟩
    · simp only [if_neg h]
      exact ⟨(belief a q).property.1,(belief a q).property.2,by rintro rfl;simp [assessment,belief]⟩
  · intro i p
    constructor
    · rintro ⟨h,u⟩
      simp only [Bool.false_eq_true,if_false]
      linarith
    · intro t h
      simp [not_lt.mpr h.le,h.ne.symm]

/-- Simultaneous validity for every market, including all off-path real
    prices, the type-conditioned interim payoffs and role symmetry. -/
theorem pooling :
    (gold Baseline.par).feasible a.val (assessment a) ∧
    (submitted Baseline.par).feasible a.val (assessment a) ∧
    (∀ i c, (assessment a).first i c = Measure.dirac a.val) ∧
    (gold Baseline.par).value a.val (assessment a) = (submitted Baseline.par).value a.val (assessment a) := by
  refine ⟨equilibrium a,typed a,fun _ _ => rfl,?_⟩
  funext i c
  exact profit a i c

/-- Answering the ten pooling requests does not enumerate all Bayesian
    assessments: an off-path quote after a deviation can still differ.
    Here the premise of Pool.secondDecision is discharged constructively. -/
theorem largerSet :
    ∃ y : Strategies, (gold Baseline.par).feasible a.val y ∧
      y.first = (assessment a).first ∧ interim a.val y = interim a.val (assessment a) ∧
      (∀ x : Strategies, (submitted Baseline.par).feasible a.val x →
        x.second true 0 a.val (some true) ≠ y.second true 0 a.val (some true)) :=
  (Pool.secondDecision a.property.1 (s:=assessment a) (fun _ _ => rfl) (equilibrium a)).2

theorem allEquilibriaDiffer (a : Prior) :
    ¬ PlanGraph.Equivalent (gold Baseline.par) (submitted Baseline.par) := by
  obtain ⟨y,hy,_,_,off⟩ := largerSet a
  refine PlanGraph.refOnly a.val y ⟨a.property.1.le,a.property.2.le⟩ hy ?_
  rintro ⟨x,hx,e,_⟩
  exact off x hx (congrArg (fun s : Strategies => s.second true 0 a.val (some true)) e)
end Interior
theorem effective (a : Fin 10 → Interior.Prior) :
    ∃ x : Fin 10 → Strategies, ∀ k,
      (gold Baseline.par).feasible (a k).val (x k) ∧
      (submitted Baseline.par).feasible (a k).val (x k) ∧
      (∀ i c, (x k).first i c = Measure.dirac (a k).val) ∧
      (gold Baseline.par).value (a k).val (x k) = (submitted Baseline.par).value (a k).val (x k) :=
  ⟨fun k => Interior.assessment (a k),fun k => Interior.pooling (a k)⟩

namespace Interior.Lift
open Set
set_option maxHeartbeats 4200000
variable (a : Prior) (s : Strategies)
def valid (i : Firm) (p q : ℝ) (w : Winner) :=
  (w=none ∧ p>1 ∧ q>1) ∨ (w=some i ∧ p≤q ∧ p≤1) ∨ (w=some (!i) ∧ q≤p ∧ q≤1)
theorem relevant (i : Firm) (p q : ℝ) (w : Winner) (h : supportHistory i p q w) : valid i p q w := by
  cases w with
  | none => exact .inl ⟨rfl,h⟩
  | some j =>
    have sp (x y : ℝ) (h : 0 < sale x y) : x≤y ∧ x≤1 := by
      unfold sale at h
      split_ifs at h <;> constructor <;> linarith
    by_cases hji : j=i
    · exact Or.inr (.inl ⟨congrArg some hji,sp _ _ (by simpa [supportHistory,hji] using h)⟩)
    · have hj : j = !i := by cases j <;> cases i <;> simp_all
      exact Or.inr (.inr ⟨congrArg some hj,sp _ _ (by simpa [supportHistory,hji] using h)⟩)
theorem unique (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ z,f μ z = f ν z) : μ = ν := by
  apply Measure.ext_of_Iic
  intro z
  have e := congrArg ENNReal.ofReal (h z)
  simpa [f,ENNReal.ofReal_toReal (measure_ne_top _ _)] using e
structure Data (b : ℝ → Prior) : Prop where
  first : ∀ i c,s.first i c = Measure.dirac a.val
  meas : ∀ i,Measurable (s.posterior i)
  bound : ∀ i p,0≤s.posterior i p ∧ s.posterior i p≤1
  sym : ∀ i p, s.posterior i p = s.posterior (!i) p
  own : ∀ i p, p≤1 → s.posterior i p = (b p).val
  here : b a.val = a
  high : ∀ z,1<z → b z = a
  low : ∀ z,z<a.val → z+(b z).val ≤ 3*a.val/2
  kernels : ∀ i w,Measurable (fun u : ℝ × ℝ => s.second i u.1 u.2 w)
  symmetry : ∀ i p q w,valid i p q w →
    s.second (!i) p q (w.elim none fun j => some (!j))=s.second i p q w
  no : ∀ i p q,p>1 → q>1 → s.second i p q none=Measure.dirac 0
  both : ∀ i p q,p≤q → p≤1 →
     s.second i p q (some i) = seller (b p) ∧ s.second (!i) q p (some i) = buyer (b p)
theorem extractData (h : (submitted Baseline.par).feasible a.val s) : ∃ b,Data a s b := by
  obtain ⟨m,t,_,cdf',_,dev,_,fst,sw,hist,_⟩ := h
  have int (z : ℝ) (hz : z≤1) : 0<s.posterior true z ∧ s.posterior true z<1 := by
    have h := hist true z z (some true) ⟨Or.inr (Or.inl ⟨rfl,le_rfl,hz⟩),by simp⟩
    exact ⟨h.1,h.2.1⟩
  let b : ℝ → Prior := fun z => if h : z≤1 then ⟨_,int z h⟩ else a
  have own (i : Firm) (z : ℝ) (hz : z≤1) : s.posterior i z = (b z).val := by
    simp only [b,dif_pos hz]
    cases i
    · exact (sw false z z none).1
    · rfl
  refine ⟨b,fun i c => (fst i c).2.2.1,fun i => (m i true).2.2.1,
    fun i p => (t i p).1,fun i p => (sw i p p none).1,own,?_,?_,?_,
    fun i => (m i true).2.2.2,fun i p q w => (sw i p q w).2.1,?_,?_⟩
  · exact Subtype.ext ((own true _ a.property.2.le).symm.trans (t true a.val).2)
  · intro z h;simp [b,not_le.mpr h]
  · intro z h
    rw [← own true z (h.trans a.property.2).le]
    simpa [h] using dev true false z
  · intro i p q hp hq
    exact (sw i p q none).2.2 ⟨rfl,Or.inl ⟨rfl,hp,hq⟩⟩
  · intro i p q hpq hp
    have ok : valid i p q (some i) := Or.inr (Or.inl ⟨rfl,hpq,hp⟩)
    have ok' : valid (!i) q p (some i) := Or.inr (Or.inr ⟨by simp,hpq,hp⟩)
    haveI := (m i true).2.1 p q (some i) ok
    haveI := (m (!i) true).2.1 q p (some i) ok'
    have facts (z : ℝ) :=
      cdf' i p q (some i) z ⟨ok,by simp,by simp only [if_true,own i p hp];exact (b p).property⟩
    constructor
    · apply unique
      intro z
      rw [sellerFunction,← own i p hp]
      simpa only [if_true] using (facts z).1
    · apply unique
      intro z
      rw [buyerFunction,← own i p hp]
      simpa only [if_true] using (facts z).2


variable (b : ℝ → Prior)
def lifted : Strategies where
  first := fun _ _ => Measure.dirac a.val
  posterior := s.posterior
  second := fun i x y w => match w with
    | none => Measure.dirac 0
    | some j => if j=i then seller (b x) else buyer (b y)
theorem carry (d : Data a s b) (i : Firm) (p q : ℝ) (w : Winner)
    (h : valid i p q w) : (lifted a s b).second i p q w = s.second i p q w := by
  rcases h with ⟨rfl,hp,hq⟩|⟨rfl,hpq,hp⟩|⟨rfl,hqp,hq⟩
  · exact (d.no i p q hp hq).symm
  · simpa [lifted] using (d.both i p q hpq hp).1.symm
  · have e := (d.both (!i) q p hqp hq).2.symm
    cases i <;> simpa [lifted] using e
theorem branches (d : Data a s b) :
    Measurable (fun z => seller (b z)) ∧ Measurable (fun z => buyer (b z)) := by
  let i : Firm := true
  have m (j : Firm) : Measurable (fun z => s.second j z z (some i)) :=
    (d.kernels j (some i)).comp (measurable_id.prod_mk measurable_id)
  have e : (fun z => seller (b z)) =
      (fun z => if z≤1 then s.second i z z (some i) else seller a) := by
    funext z
    split
    · exact (d.both i z z le_rfl (by assumption)).1.symm
    · rw [d.high z (lt_of_not_ge (by assumption))]
  have g : (fun z => buyer (b z)) =
      (fun z => if z≤1 then s.second (!i) z z (some i) else buyer a) := by
    funext z
    split
    · exact (d.both i z z le_rfl (by assumption)).2.symm
    · rw [d.high z (lt_of_not_ge (by assumption))]
  rw [e,g]
  exact ⟨Measurable.ite measurableSet_Iic (m _) measurable_const,
    Measurable.ite measurableSet_Iic (m _) measurable_const⟩
theorem kernels (d : Data a s b) : probabilityStrategies (lifted a s b) := by
  refine ⟨fun _ _ => by simp [lifted],?_,?_⟩
  · intro i p q w
    cases w with
    | none => simp [lifted]
    | some j =>
      change (if j=i then seller (b p) else buyer (b q)) univ = _
      split <;> exact measure_univ
  · intro i w A ha
    cases w with
    | none => exact measurable_const
    | some j =>
      apply (Measure.measurable_coe ha).comp
      by_cases h : j=i
      · simp only [lifted,if_pos h]
        exact (branches a s b d).1.comp measurable_fst
      · simp only [lifted,if_neg h]
        exact (branches a s b d).2.comp measurable_snd
theorem beliefs (d : Data a s b) : consistent a.val (lifted a s b) := by
  intro i
  refine ⟨d.meas i,d.bound i,?_⟩
  intro A hA
  have v : s.posterior i a.val = a.val := by rw [d.own i _ a.property.2.le,d.here]
  by_cases h : a.val ∈ A <;> simp [lifted,setIntegral_dirac,Measure.dirac_apply,hA,h,Set.indicator,v] <;> ring
theorem noWinner (i : Firm) (x y β : ℝ) :
    secondValue (lifted a s b) i x y none β = 0 := by
  simp [secondValue,returnAt,lifted,integral_dirac,monopoly]
theorem won (i : Firm) (x y β : ℝ) :
    secondValue (lifted a s b) i x y (some i) β =
      amount (seller (b x)) (buyer (b x)) β := by
  cases i <;> simp [lifted,secondValue,returnAt,amount,gain]
theorem lost (i : Firm) (x y β : ℝ) :
    secondValue (lifted a s b) i x y (some (!i)) β =
      amount (buyer (b y)) (seller (b y)) β := by
  cases i <;> simp [lifted,secondValue,returnAt,amount,gain]

theorem finite (i : Firm) (x y : ℝ) (w : Winner) (β : ℝ) :
    Integrable (returnAt (lifted a s b) i x y w β) ((lifted a s b).second i x y w) := by
  cases w with
  | none => exact Pool.integrableAt _ _
  | some j =>
    cases i <;> cases j <;> simp [lifted,returnAt]
    all_goals first | exact sellFinite (b x) β | exact buyFinite (b y) β

theorem best (d : Data a s b) : continuationOptimal (lifted a s b) := by
  intro i p q w hw
  refine ⟨finite _ _ _ _ _ _ _ _,?_⟩
  intro v
  cases w with
  | none =>
    rw [noWinner]
    simpa [competition,returnAt,lifted,integral_dirac] using Baseline.risk v
  | some j =>
    have e (i : Firm) (hx : j ≠ i) (hs : supportHistory i p q (some j)) : s.posterior i q = (b q).val := by
      apply d.own
      have ht := relevant i p q (some j) hs
      rcases ht with ⟨hne,_⟩|⟨he,_⟩|⟨_,_,le⟩
      · contradiction
      · exact (hx (Option.some.inj he)).elim
      · exact le
    have ee := fun (hn : j ≠ i) => e i hn hw
    cases i <;> cases j <;> simp [competition,returnAt,lifted,secondValue] 
    all_goals try rw [ee (by decide)]
    all_goals first
      | simpa [amount,gain] using (sellerBest (b p) v).trans_eq (sellValue (b p)).symm
      | simpa [amount,gain] using (buyerBest (b q) v).trans_eq (buyValue (b q)).symm


theorem firstWin (i : Firm) (c t : Short) (x : ℝ) :
    afterSale (lifted a s b) i c t x a.val (some i) =
      if c then 0 else (b x).val := by
  cases i <;> cases c <;> cases t <;> simp [afterSale,won,sellValue]

theorem firstLoss (D : Data a s b) (i : Firm) (c t : Short) (x : ℝ) :
    afterSale (lifted a s b) i c t x a.val (some (!i)) =
      amount (buyer a) (seller a) (if t then 0 else 1) := by
  have e : b a.val = a := D.here
  unfold afterSale
  have ni : some (!i) ≠ some i := by cases i <;> decide
  simp [ni,lost,e]
theorem initial (D : Data a s b) (i : Firm) (c : Short) (x : ℝ) :
    firstReturn a.val (lifted a s b) i c x =
    sale x a.val * (x+(if c then 0 else (b x).val)) + sale a.val x * a.val := by
  have n (c t : Short) : afterSale (lifted a s b) i c t x a.val none = 0 := by
    simp [afterSale,noWinner]
  have h (j : Firm) (c : Short) : (lifted a s b).first j c = Measure.dirac a.val := rfl
  simp only [firstReturn,h,integral_dirac,twoPeriods,firstWin,firstLoss a s b D,n,if_true,if_false,
    Bool.false_eq_true]
  linear_combination sale a.val x * averaged a

theorem onPath (D : Data a s b) (i : Firm) (c : Short) :
    firstReturn a.val (lifted a s b) i c a.val = earnings a c := by
  rw [initial a s b D]
  have h := a.property.2
  cases c <;> simp [earnings,D.here,sale,not_lt.mpr h.le] <;> ring
theorem profit (D : Data a s b) (i : Firm) (c : Short) :
    interim a.val (lifted a s b) i c = earnings a c := by
  rw [interim,show (lifted a s b).first i c = Measure.dirac a.val from rfl,integral_dirac,onPath a s b D]
theorem incentive (D : Data a s b) (i : Firm) (c : Short) (x : ℝ) :
    firstReturn a.val (lifted a s b) i c x ≤ interim a.val (lifted a s b) i c := by
  rw [profit a s b D]
  rcases lt_trichotomy x a.val with h|rfl|h
  · have v := h.trans a.property.2
    rw [initial a s b D]
    cases c <;> simp [sale,h,not_lt.mpr v.le,not_lt.mpr a.property.2.le,not_lt.mpr h.le,h.ne.symm,
      earnings] <;> linarith [D.low x h]
  · exact (onPath a s b D _ _).le
  · have w : sale x a.val = 0 := by
      unfold sale
      split <;> simp [not_lt.mpr h.le,h.ne.symm]
    rw [initial a s b D,w]
    cases c <;> simp [sale,h,not_lt.mpr a.property.2.le,earnings] <;> linarith [a.property.1]
theorem equilibrium (D : Data a s b) : (gold Baseline.par).feasible a.val (lifted a s b) := by
  refine ⟨kernels a s b D,beliefs a s b D,best a s b D,fun i x y w u _ _ => finite a s b i x y w u,?_⟩
  intro i c
  exact ⟨Pool.integrableAt _ _,fun x => ⟨fun _ => Pool.integrableAt _ _,incentive a s b D i c x⟩⟩


theorem sound (h : (submitted Baseline.par).feasible a.val s) :
    ∃ y, (gold Baseline.par).feasible a.val y ∧ y.first = s.first ∧ y.posterior = s.posterior ∧
       (∀ i p q w,supportHistory i p q w → y.second i p q w = s.second i p q w) ∧
       (∀ i p q w,supportHistory i p q w →
         y.second (!i) p q (w.elim none fun j => some (!j))=y.second i p q w) ∧
       (∀ i p,y.posterior i p = y.posterior (!i) p) ∧
       (∀ i c,y.first i c = Measure.dirac a.val) ∧
       (gold Baseline.par).value a.val y=(submitted Baseline.par).value a.val s := by
  obtain ⟨b,d⟩ := extractData a s h
  refine ⟨lifted a s b,equilibrium a s b d,?_,rfl,fun i p q w hh => carry a s b d i p q w (relevant i p q w hh),?_,d.sym,fun _ _ => rfl,?_⟩
  · funext i c;exact (d.first i c).symm
  · intro i p q w _
    cases i <;> cases w with
    | none => rfl
    | some j => cases j <;> rfl
  · funext i c;exact profit a s b d i c
end Interior.Lift
end
#print axioms zeroCase
#print axioms Interior.averaged
#print axioms Interior.buyerBest
#print axioms Interior.sellerBest
#print axioms Interior.sellFinite
#print axioms Interior.sellValue
#print axioms Interior.kernels
#print axioms Interior.beliefs
#print axioms Interior.best
#print axioms Interior.initial
#print axioms Interior.profit
#print axioms Interior.incentive
#print axioms Interior.equilibrium
#print axioms Interior.cdfEarn
#print axioms Interior.buyerFunction
#print axioms Interior.atom
#print axioms Interior.largerSet
#print axioms Interior.allEquilibriaDiffer
#print axioms Interior.typed
#print axioms Interior.pooling
#print axioms Interior.buyProb
#print axioms Interior.supported
#print axioms Interior.saleInt
#print axioms Interior.buySale
#print axioms Baseline.profit
#print axioms Baseline.equilibrium
#print axioms Baseline.separation
#print axioms effective

#print axioms Pool.keepProfit
#print axioms Pool.interior

#print axioms Pool.secondDecision

#print axioms Pool.interiorGraph

#print axioms Interior.Lift.extractData
#print axioms Interior.Lift.sound

#check zeroCase
#check Interior.averaged
#check Interior.buyerBest
#check Interior.sellerBest
#check Interior.sellFinite
#check Interior.sellValue
#check Interior.kernels
#check Interior.beliefs
#check Interior.best
#check Interior.initial
#check Interior.profit
#check Interior.incentive
#check Interior.equilibrium
#check Interior.cdfEarn
#check Interior.buyerFunction
#check Interior.atom
#check Interior.largerSet
#check Interior.allEquilibriaDiffer
#check Interior.typed
#check Interior.pooling
#check Interior.buyProb
#check Interior.supported
#check Interior.saleInt
#check Interior.buySale
#check Baseline.profit
#check Baseline.equilibrium
#check Baseline.separation
#check effective
#check Pool.keepProfit
#check Pool.interior
#check Pool.secondDecision
#check Pool.interiorGraph
#check Interior.Lift.extractData
#check Interior.Lift.sound
