import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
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
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
-- import Mathlib.MeasureTheory.Integral.IntervalIntegral
-- import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open BoundedPricing MeasureTheory Set Filter
namespace Curve
abbrev F := ℝ → ℝ

def area (u v : ℝ) (f : F) := ∫ x, if u ≤ x ∧ x ≤ v then f x else 0
def valid (f : F) := (∀ x, x ≥ 0 → f x ≥ 0 ∧ f x ≤ 1) ∧
    ∀ u, u > 0 → area 0 u (fun x => 1+f x) > 0
def anchor (h : ℝ) (f : F) (s : ℝ) : ℝ :=
  if s ≤ h then -area s h f else area h s f
def view (a : F) : F := fun s => if s ≥ 0 then a s else 0
def score (d : Input) (z : F) (h : ℝ) (a f : F) :=
  area 0 h (fun s => d.rate * Real.exp (d.rate * a s) * f s * (d.inverse (1-f s) + z s))
def returns (d : Input) (z : F) (h : ℝ) :=
  range (fun f : F => if valid f then score d z h (anchor h f) f else 0)
def eqAE (f g : F) := f =ᵐ[volume.restrict (Ici 0)] g

theorem areaEq (u v : ℝ) (f : F) : area u v f = ∫ x in Icc u v, f x := by
  rw [← integral_indicator measurableSet_Icc]
  unfold area
  apply integral_congr_ae
  exact eventually_of_forall (fun x => by simp only [Set.indicator,Set.mem_Icc])

theorem bounded (f : F) (hf : valid f) (u : ℝ) (hu : 0 < u) : IntegrableOn f (Icc 0 u) := by
  have hz := hf.2 u hu
  rw [areaEq] at hz
  have hint : IntegrableOn (fun x => 1 + f x) (Icc 0 u) := by
    by_contra hn
    rw [integral_undef hn] at hz
    exact lt_irrefl _ hz
  have one : IntegrableOn (fun _ => (1:ℝ)) (Icc 0 u) :=
    integrableOn_const.mpr (Or.inr measure_Icc_lt_top)
  have h : (fun x => 1 + f x - 1) = f := by funext x;ring
  rw [← h]
  exact hint.sub one

theorem measured (f : F) (hf : valid f) : AEMeasurable f (volume.restrict (Ici 0)) := by
  have cov : Ici (0:ℝ) = ⋃ n : ℕ, Icc (0:ℝ) (↑n+1) := by
    ext x
    constructor
    · intro hx
      obtain ⟨n,h⟩ := exists_nat_gt x
      exact mem_iUnion.mpr ⟨n,hx,by linarith⟩
    · intro hx
      obtain ⟨_,h⟩ := mem_iUnion.mp hx
      exact h.1
  rw [cov,aemeasurable_iUnion_iff]
  exact fun i => (bounded f hf _ (by positivity)).1.aemeasurable

theorem regular (f : F) (hf : valid f) :
    ∃ g : F, Measurable (view g) ∧ (∀ s, 0 ≤ s → g s ∈ Icc (0:ℝ) 1) ∧ eqAE f g := by
  let h := measured f hf
  let g := fun x => max 0 (min 1 (h.mk f x))
  refine ⟨g,?_,?_,?_⟩
  · exact (measurable_const.max (measurable_const.min h.measurable_mk)).piecewise
      measurableSet_Ici measurable_const
  · exact fun s _ => ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  · unfold eqAE
    filter_upwards [h.ae_eq_mk,ae_restrict_mem measurableSet_Ici] with x hx h0
    have b := hf.1 x h0
    simp only [g,← hx,min_eq_right b.2,max_eq_right b.1]

theorem admitted (h : ℝ) (a : IssuedPath) (ha : pathOK h a) : valid a.purchase := by
  refine ⟨ha.2.2.1,?_⟩
  intro u hu
  rw [areaEq]
  have hme : AEMeasurable a.purchase (volume.restrict (Icc 0 u)) := by
    apply ha.2.1.aemeasurable.congr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact if_pos hx.1
  have hc (t : ℝ) : IntegrableOn (fun _ => t) (Icc 0 u) :=
    integrableOn_const.mpr (Or.inr measure_Icc_lt_top)
  have hi : IntegrableOn a.purchase (Icc 0 u) := by
    apply Integrable.mono' (hc 1) hme.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have b := ha.2.2.1 x hx.1
    rw [Real.norm_eq_abs,abs_of_nonneg b.1]
    exact b.2
  calc
    (0:ℝ) < ∫ _ in Icc (0:ℝ) u, (1:ℝ) := by
      rw [setIntegral_const,Real.volume_Icc,smul_eq_mul,mul_one,sub_zero,ENNReal.toReal_ofReal hu.le]
      exact hu
    _ ≤ _ := setIntegral_mono_on (hc 1) ((hc 1).add hi) measurableSet_Icc
      (fun x hx => le_add_of_nonneg_right (ha.2.2.1 x hx.1).1)

theorem anchorEq (h s : ℝ) (f : F) : anchor h f s = ∫ x in h..s, f x := by
  unfold anchor
  split
  · next hs =>
    rw [intervalIntegral.integral_symm s h,intervalIntegral.integral_of_le hs,areaEq,
      integral_Icc_eq_integral_Ioc]
  · next hs =>
    rw [intervalIntegral.integral_of_le (le_of_not_ge hs),areaEq,integral_Icc_eq_integral_Ioc]

theorem regularPath (h : ℝ) (hh : 0 ≤ h) (f : F) (hf : valid f) :
    ∃ a : IssuedPath, pathOK h a ∧ a.cumulative = anchor h f ∧ eqAE f a.purchase := by
  obtain ⟨g,hm,hb,he⟩ := regular f hf
  refine ⟨⟨anchor h f,g⟩,⟨?_,hm,hb,?_⟩,rfl,he⟩
  · change anchor h f h = 0
    rw [anchorEq,intervalIntegral.integral_same]
  · intro u v hu huv
    have ii (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) : IntervalIntegrable f volume s t := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hst]
      refine (bounded f hf (t+1) (by linarith)).mono_set ?_
      intro x hx
      exact ⟨hs.trans hx.1,hx.2.trans (by linarith)⟩
    have ih : IntervalIntegrable f volume h u := by
      rcases le_total h u with e|e
      · exact ii _ _ hh e
      · exact (ii _ _ hu e).symm
    have adj := intervalIntegral.integral_add_adjacent_intervals ih (ii u v hu huv)
    have eq : (∫ x in Icc u v, f x) = ∫ x in Icc u v, g x :=
      integral_congr_ae (he.filter_mono (ae_mono (Measure.restrict_mono
        (fun _ hx => hu.trans hx.1) le_rfl)))
    change anchor h f v - anchor h f u = ∫ x in Icc u v, g x
    rw [anchorEq,anchorEq,← eq,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le huv]
    exact sub_eq_of_eq_add' adj.symm

theorem recover (h : ℝ) (hh : 0 ≤ h) (a : IssuedPath) (ha : pathOK h a)
    (x : ℝ) (hx : 0 ≤ x) : anchor h a.purchase x = a.cumulative x := by
  unfold anchor
  split
  · next h1 =>
    rw [areaEq,← ha.2.2.2 x h hx h1,ha.1]
    ring
  · next h1 =>
    rw [areaEq,← ha.2.2.2 h x hh (le_of_not_ge h1),ha.1,sub_zero]

theorem sameValue (d : Input) (h : ℝ) (c f z w : F) (a : IssuedPath)
    (hc : ∀ x, 0 ≤ x → c x = a.cumulative x)
    (hf : eqAE f a.purchase) (hz : ∀ x ∈ Icc 0 h, z x = w x) :
    score d z h c f = BoundedPricing.integral d w h a := by
  unfold score BoundedPricing.integral
  rw [areaEq]
  apply integral_congr_ae
  have he : f =ᵐ[volume.restrict (Icc 0 h)] a.purchase :=
    hf.filter_mono (ae_mono (Measure.restrict_mono (fun _ hx => hx.1) le_rfl))
  filter_upwards [he,ae_restrict_mem measurableSet_Icc] with x e hx
  rw [hc x hx.1,e,hz x hx]

def stopped : IssuedPath := ⟨fun _ => 0,fun _ => 0⟩
theorem stopOK (h : ℝ) : pathOK h stopped := by
  simp [stopped,pathOK,measurable_const]
theorem stopValue (d : Input) (z : F) (h : ℝ) :
    BoundedPricing.integral d z h stopped = 0 := by
  simp [stopped,BoundedPricing.integral]

theorem sameSet (d : Input) (h : ℝ) (hh : 0 ≤ h) (z w : F)
    (hz : ∀ x ∈ Icc 0 h, z x = w x) :
    returns d z h =
      {v : ℝ | ∃ a, pathOK h a ∧ v = BoundedPricing.integral d w h a} := by
  ext v
  constructor
  · rintro ⟨f,rfl⟩
    by_cases good : valid f
    · obtain ⟨a,ha,eq,ae⟩ := regularPath h hh f good
      refine ⟨a,ha,?_⟩
      dsimp only
      rw [if_pos good]
      exact sameValue d h _ _ _ _ a (fun x _ => congrFun eq.symm x) ae hz
    · refine ⟨stopped,stopOK h,?_⟩
      dsimp only
      rw [if_neg good,stopValue]
  · rintro ⟨a,ha,rfl⟩
    refine ⟨a.purchase,?_⟩
    dsimp only
    rw [if_pos (admitted h a ha)]
    exact sameValue d h _ _ _ _ a (recover h hh a ha) EventuallyEq.rfl hz

theorem zeroH (d : Input) (n : ℕ) : optimum d n 0 = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [optimum]
    have e : {v : ℝ | ∃ a, pathOK 0 a ∧
         v = BoundedPricing.integral d (optimum d n) 0 a} = {0} := by
      ext v
      constructor
      · rintro ⟨a,_,rfl⟩
        exact zeroDuration d _ a
      · rintro rfl
        exact ⟨stopped,stopOK 0,(stopValue d _ 0).symm⟩
    rw [e,csSup_singleton]
def continuation (d : Input) (n : ℕ) (z : ℕ → F) :=
  ((∀ h, h ≥ 0 → z 0 h = 0) ∧ (∀ k, k ≤ n → z k 0 = 0)) ∧
    ∀ k, k < n → ∀ h, h > 0 ∧ h ≤ d.duration → z (k+1) h = sSup (returns d (z k) h)

theorem unique (d : Input) (n : ℕ) (z : ℕ → F) (hz : continuation d n z)
    (k : ℕ) (hk : k ≤ n) (h : ℝ) (hh : h ∈ Icc 0 d.duration) :
    z k h = optimum d k h := by
  induction k generalizing h with
  | zero => exact hz.1.1 h hh.1
  | succ k ih =>
    rcases eq_or_lt_of_le hh.1 with e|pos
    · subst h
      exact (hz.1.2 _ hk).trans (zeroH d _).symm
    rw [hz.2 k hk h ⟨pos,hh.2⟩,optimum,
      sameSet d h hh.1 (z k) (optimum d k) (fun s hs =>
        ih (by omega) s ⟨hs.1,hs.2.trans hh.2⟩)]

theorem exactCont (d : Input) (n : ℕ) : continuation d n (optimum d) := by
  refine ⟨⟨fun _ _ => rfl,fun k _ => zeroH d k⟩,?_⟩
  intro k _ h hh
  rw [optimum,sameSet d h hh.1.le _ (optimum d k) (fun _ _ => rfl)]

abbrev Data := F × F × (ℕ → F)
theorem witness (n : GParam) (d : GInput n) (x : Data) :
    (submitted n).feasible d x ↔ valid x.2.1 ∧
      (∀ t, x.1 t = view (anchor d.duration x.2.1) t) ∧ continuation d n x.2.2 := by
  simp only [submitted,valid,view,anchor,continuation,returns,score,area]

theorem exactCost (n : GParam) (d : GInput n) (x : Data) :
    (submitted n).value d x = score d (x.2.2 n) d.duration x.1 x.2.1 := rfl

end Curve
open Curve
theorem effective (n : GParam) : PlanGraph.Equivalent (gold n) (submitted n) := by
  apply PlanGraph.equivalentOfTransfers (a := gold n) (b := submitted n) rfl
  · intro d hd a ha
    have hh : 0 ≤ d.duration := hd.2.2.2.1
    let x : Data := (view a.cumulative,a.purchase,optimum d)
    refine ⟨x,(witness n d x).mpr ⟨admitted d.duration a ha,?_,exactCont d n⟩,rfl,?_⟩
    · intro t
      by_cases ht : 0 ≤ t
      · exact (if_pos ht).trans ((recover d.duration hh a ha t ht).symm.trans (if_pos ht).symm)
      · exact (if_neg ht).trans (if_neg ht).symm
    · rw [exactCost]
      exact sameValue d d.duration _ _ _ (optimum d n) a
        (fun _ ht => if_pos ht) EventuallyEq.rfl (fun _ _ => rfl)
  · intro d hd x hx
    have hh : 0 ≤ d.duration := hd.2.2.2.1
    obtain ⟨good,obs,cont⟩ := (witness n d x).mp hx
    obtain ⟨a,ha,eq,ae⟩ := regularPath d.duration hh x.2.1 good
    refine ⟨a,ha,?_,?_⟩
    · change view a.cumulative = x.1
      rw [eq]
      exact (funext obs).symm
    · rw [exactCost]
      symm
      exact sameValue d d.duration _ _ _ (optimum d n) a
        (fun t ht => (obs t).trans ((if_pos ht).trans (congrFun eq.symm t))) ae
        (Curve.unique d n _ cont n le_rfl)
end
#print axioms Curve.regular
#print axioms Curve.admitted
#print axioms Curve.recover
#print axioms Curve.regularPath
#print axioms Curve.sameSet
#print axioms Curve.unique
#print axioms Curve.witness
#print axioms effective

#check effective

#check Curve.regular
#check Curve.admitted
#check Curve.recover
#check Curve.regularPath
#check Curve.sameSet
#check Curve.unique
#check Curve.witness
#check effective
