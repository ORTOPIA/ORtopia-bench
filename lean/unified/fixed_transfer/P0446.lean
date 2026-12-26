import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import PlanGraph
import Submission
import Pilot

namespace AdaptedBookingScopes
noncomputable section
def offer {p : Parameter} (w : Path p) (t : Nat) (j : J p) : ℝ :=
  if ht : t < p.knownPeriods then w ⟨t,ht⟩ j else 0
def seen {p : Parameter} (info : Information) (t : T p) (w : Path p) : Path p :=
  let upper := match info with | .startingHorizon => p.decisions | .printedHorizon => p.knownPeriods
  fun k j => if t.val ≤ k.val ∧ k.val < upper then w k j else 0
def seat {p : Parameter} (d : Input p) (i : I p) : Action p → Nat
  | none => 0
  | some j => d.useSeats i j
end
end AdaptedBookingScopes

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 6400
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
def airline (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  let base := AdaptedBookingScopes.model .printedHorizon .probabilityLaw .paper p
  {base with accepts := fun d => base.accepts d ∧ 0<p.legs ∧ 0<p.itineraries}
theorem previous (p : GParam) (d : GInput p) (hd : (gold p).accepts d) :
    (airline p).accepts d := ⟨⟨hd.1.1,trivial,trivial⟩,hd.2⟩
#print axioms previous
open AdaptedBookingScopes MeasureTheory Filter
open scoped BigOperators
namespace Booking
variable {p : GParam}
abbrev Valid (w : Path p) : Prop :=
  ∀ t, (∀ j, w t j ≥ 0) ∧ ∀ i j, 0 < w t i ∧ 0 < w t j → i=j
abbrev Seats (d : Input p) (i : I p) (a : Action p) : ℝ := AdaptedBookingScopes.seat d i a
abbrev Fit (d : Input p) (x : Rule p) (w : Path p) : Prop :=
  ∀ i, (∑ t, Seats d i (x.accept t w)) ≤ d.capacity i ∧
    ∀ t, Seats d i (x.accept t w) ≤ d.capacity i -
       ∑ u, if t.val < u.val then Seats d i (x.accept u w) else 0
abbrev Same (d : Input p) (x y : Rule p) : Prop :=
  ∀ᵐ w ∂d.law, ∀ t, x.accept t w = y.accept t w
abbrev Mask (t : T p) : Path p → Path p := AdaptedBookingScopes.seen .printedHorizon t
local instance : MeasurableSpace (Action p) := ⊤
theorem valid_ae (d : Input p) (hd : (airline p).accepts d) :
    ∀ᵐ w ∂d.law, Valid w := by
  apply ae_all_iff.mpr
  intro t
  filter_upwards [(hd.1.1.2.2.2.2.1 t).1] with w hw
  exact ⟨hw.1,fun i j h => hw.2 i j h.1 h.2⟩
theorem selection (d : Input p) (i : I p) (a : Action p) :
    (∑ j, if a=some j then (d.useSeats i j:ℝ) else 0) = Seats d i a := by
  cases a with
  | none => simp [Seats]; exact (Nat.cast_zero (R:=ℝ)).symm
  | some k => simp [Seats]; rfl
theorem fare (w : Path p) (t : T p) (a : Action p) :
    (∑ j, if a=some j then (∑ k, if k.val=t.val then w k j else 0) else 0) =
      (match a with | none => 0 | some j => AdaptedBookingScopes.offer w t.val j) := by
  cases a with
  | none => simp
  | some j =>
    simp only [Option.some.injEq, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    by_cases h : t.val < p.knownPeriods
    · rw [Finset.sum_eq_single (⟨t.val,h⟩:K p)]
      · change (if t.val = t.val then _ else _) = (if e : t.val < p.knownPeriods then w ⟨t.val,e⟩ j else 0)
        rw [if_pos rfl,dif_pos h]
      · exact fun k _ ne => if_neg (fun e => ne (Fin.ext e))
      · simp
    · have ne (k : K p) : k.val ≠ t.val := fun e => h (e ▸ k.isLt)
      change _ = (if e : t.val < p.knownPeriods then w ⟨t.val,e⟩ j else 0)
      simp [ne,h]
theorem val (d : Input p) (x y : Rule p) (h : Same d x y) :
    (airline p).value d x = (submitted p).value d y := by
  apply integral_congr_ae
  filter_upwards [h] with w hw
  apply Finset.sum_congr rfl
  intro t _
  rw [hw t]
  exact (fare w t _).symm
theorem mask_valid (t : T p) (w : Path p) (hw : Valid w) :
    Valid (Mask t w) := by
  intro k
  change (∀ j, (if t.val ≤ k.val ∧ k.val < p.knownPeriods then w k j else 0) ≥ 0) ∧
    ∀ i j, 0 < (if t.val ≤ k.val ∧ k.val < p.knownPeriods then w k i else 0) ∧
      0 < (if t.val ≤ k.val ∧ k.val < p.knownPeriods then w k j else 0) → i=j
  split
  · exact hw k
  · simp
theorem mask_meas (t : T p) : Measurable (Mask t) := by
  refine measurable_pi_lambda _ (fun k => measurable_pi_lambda _ (fun j => ?_))
  change Measurable (fun w : Path p => if t.val ≤ k.val ∧ k.val < p.knownPeriods then w k j else 0)
  split
  · exact (measurable_pi_apply j).comp (measurable_pi_apply k)
  · exact measurable_const
theorem causal (d : Input p) (x : Rule p) (hx : (airline p).feasible d x)
    (t : T p) (w v : Path p) (h : ∀ k j, k.val ≥ t.val → w k j = v k j) :
    x.accept t w = x.accept t v := by
  have eq : Mask t w = Mask t v := by
    funext k j
    change (if t.val ≤ k.val ∧ k.val < p.knownPeriods then w k j else 0) =
       (if t.val ≤ k.val ∧ k.val < p.knownPeriods then v k j else 0)
    split
    · exact h k j (by tauto)
    · rfl
  obtain ⟨s,_,hs⟩ := hx.1 t (show @MeasurableSet (Action p) ⊤ {x.accept t v} by trivial)
  change Mask t ⁻¹' s = x.accept t ⁻¹' {x.accept t v} at hs
  have hv : Mask t v ∈ s := by
    change v ∈ Mask t ⁻¹' s
    rw [hs]; exact rfl
  have hw : w ∈ Mask t ⁻¹' s := by
    change Mask t w ∈ s
    rw [eq]; exact hv
  rw [hs] at hw
  exact hw
def gate (x : Rule p) (t : T p) (w : Path p) : Action p :=
  if Valid w then x.accept t w else none
def clean (x : Rule p) : Rule p := ⟨fun t w => gate x t (Mask t w)⟩
theorem gate_meas (d : Input p) (x : Rule p) (hx : (submitted p).feasible d x)
    (t : T p) : Measurable (gate x t) := by
  have someMeas (j : J p) : MeasurableSet (gate x t ⁻¹' {some j}) := by
    have eq : gate x t ⁻¹' {some j} = (fun w : Path p =>
        if Valid w ∧ x.accept t w = some j then (1:ℝ) else 0) ⁻¹' {1} := by
      ext w
      simp only [Set.mem_preimage,Set.mem_singleton_iff,gate]
      split <;> rename_i h
      · split <;> simp_all only [and_self, true_and, eq_self_iff_true, zero_ne_one, not_true_eq_false, not_false_eq_true] <;> tauto
      · split
        · tauto
        · simp
    rw [eq]
    exact (hx.1 t).2 j (measurableSet_singleton _)
  have single (a : Action p) : MeasurableSet (gate x t ⁻¹' {a}) := by
    cases a with
    | some j => exact someMeas j
    | none =>
      have eq : gate x t ⁻¹' {none} = (⋃ j, gate x t ⁻¹' {some j})ᶜ := by
        ext w
        simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_compl_iff,Set.mem_iUnion]
        cases gate x t w <;> simp
      rw [eq]
      exact (MeasurableSet.iUnion someMeas).compl
  intro s _
  have eq : gate x t ⁻¹' s = ⋃ a : s, gate x t ⁻¹' {a.val} := by ext; simp
  rw [eq]
  exact MeasurableSet.iUnion (fun a => single a.val)
theorem backwards (d : Input p) (hd : (airline p).accepts d) (x : Rule p)
    (hx : (submitted p).feasible d x) :
    (airline p).feasible d (clean x) ∧ Same d (clean x) x := by
  have eq (w : Path p) (hw : Valid w) (t : T p) : (clean x).accept t w = x.accept t w := by
    change gate x t (Mask t w) = _
    rw [gate,if_pos (mask_valid t w hw)]
    apply (hx.1 t).1
    refine ⟨mask_valid t w hw,hw,?_⟩
    intro k j hk
    exact if_pos ⟨hk,k.isLt⟩
  refine ⟨⟨?_,?_⟩,(valid_ae d hd).mono eq⟩
  · intro t s hs
    exact ⟨gate x t ⁻¹' s,gate_meas d x hx t hs,rfl⟩
  · filter_upwards [valid_ae d hd] with w hw
    intro i
    obtain ⟨_,f,g⟩ := hx
    constructor
    · have h := g w i hw
      simp only [selection] at h
      simpa only [eq w hw] using h
    · intro t
      have h := f w t i hw
      simp only [selection] at h
      simpa only [eq w hw] using h
def fitsNow (d : Input p) (x : Rule p) (t : T p) (w : Path p) : Prop :=
  ∀ i, Seats d i (x.accept t w) ≤ d.capacity i -
       ∑ u, if t.val < u.val then Seats d i (x.accept u w) else 0
def clip (d : Input p) (x : Rule p) : Rule p :=
  ⟨fun t w => if fitsNow d x t w then x.accept t w else none⟩
theorem old_meas (d : Input p) (x : Rule p) (hx : (airline p).feasible d x) (t : T p) :
    Measurable (x.accept t) := by
  intro s _
  obtain ⟨v,hv,eq⟩ := hx.1 t (show @MeasurableSet (Action p) ⊤ s by trivial)
  rw [← eq]
  exact mask_meas t hv
theorem clip_meas (d : Input p) (x : Rule p) (hx : (airline p).feasible d x) (t : T p) :
    Measurable ((clip d x).accept t) := by
  have h (i : I p) (u : T p) : Measurable (fun w => Seats d i (x.accept u w)) :=
    (show Measurable (Seats d i) from fun _ _ => trivial).comp (old_meas d x hx u)
  have m : MeasurableSet {w | fitsNow d x t w} := by
    simp only [fitsNow,Set.setOf_forall]
    apply MeasurableSet.iInter
    intro i
    apply measurableSet_le (h i t)
    apply Measurable.const_sub
    apply Finset.measurable_sum
    intro u _
    by_cases hu : t.val < u.val
    · simp only [if_pos hu]; exact h i u
    · simp only [if_neg hu]; exact measurable_const
  exact Measurable.ite m (old_meas d x hx t) measurable_const
theorem valid_meas : MeasurableSet {w : Path p | Valid w} := by
  have m (k : K p) (j : J p) : Measurable (fun w : Path p => w k j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply k)
  simp only [Valid,Set.setOf_forall,Set.setOf_and]
  refine MeasurableSet.iInter (fun k => MeasurableSet.inter
    (MeasurableSet.iInter (fun j => measurableSet_le measurable_const (m k j)))
    (MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun j => ?_))))
  by_cases h : i=j
  · simp [h]
  · simp only [h, imp_false]
    exact ((measurableSet_lt measurable_const (m k i)).inter
      (measurableSet_lt measurable_const (m k j))).compl
theorem clip_causal (d : Input p) (x : Rule p) (hx : (airline p).feasible d x)
    (t : T p) (w v : Path p) (h : ∀ k j, k.val ≥ t.val → w k j = v k j) :
    (clip d x).accept t w = (clip d x).accept t v := by
  have agree (u : T p) (hu : t.val ≤ u.val) :=
    causal d x hx u w v (fun k j hk => h k j (hu.trans hk))
  have hsum (i : I p) : (∑ u, if t.val < u.val then Seats d i (x.accept u w) else 0) =
      ∑ u, if t.val < u.val then Seats d i (x.accept u v) else 0 := by
    apply Finset.sum_congr rfl
    intro u _
    split
    · rw [agree u (by omega)]
    · rfl
  simp only [clip, fitsNow, agree t le_rfl, hsum]
  split <;> rfl
theorem free (d : Input p) (i : I p) : Seats d i none = 0 := Nat.cast_zero
theorem nn (d : Input p) (i : I p) (a : Action p) : 0 ≤ Seats d i a := Nat.cast_nonneg _
theorem total (d : Input p) (hd : (airline p).accepts d) (x : Rule p) (w : Path p) (i : I p) :
    (∑ u, Seats d i ((clip d x).accept u w)) ≤ d.capacity i := by
  let s := Finset.univ.filter (fun u => (clip d x).accept u w ≠ none)
  by_cases hs : s.Nonempty
  · let t := s.min' hs
    have ht : (clip d x).accept t w ≠ none := (Finset.mem_filter.mp (s.min'_mem hs)).2
    have fit : fitsNow d x t w := by
      by_contra nf
      exact ht (if_neg nf)
    have bound := (le_sub_iff_add_le.mp (fit i))
    apply le_trans _ bound
    calc
      _ ≤ ∑ u, ((if t=u then Seats d i (x.accept t w) else 0) +
        (if t.val < u.val then Seats d i (x.accept u w) else 0)) := by
          apply Finset.sum_le_sum
          intro u _
          rcases lt_trichotomy u t with l|e|g
          · have no : (clip d x).accept u w = none := by
              by_contra h
              have : t ≤ u := Finset.min'_le s _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
              exact (not_le_of_lt l) this
            rw [no,free]
            exact add_nonneg (ite_nonneg (nn _ _ _) le_rfl) (ite_nonneg (nn _ _ _) le_rfl)
          · subst u
            simp only [clip,if_pos fit,if_pos rfl,lt_self_iff_false, if_false,add_zero]
            exact le_rfl
          · rw [if_neg (ne_of_lt g),zero_add,if_pos (show t.val < u.val from g)]
            by_cases f : fitsNow d x u w
            · exact le_of_eq (congrArg (Seats d i) (if_pos f))
            · rw [show (clip d x).accept u w = none from if_neg f,free]; exact nn _ _ _
      _ = _ := by simp [Finset.sum_add_distrib]
  · have no (u : T p) : (clip d x).accept u w = none := by
      by_contra h
      exact hs ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
    simpa only [no,free,Finset.sum_const_zero] using (hd.1.1.2.2.1 i)
theorem forward (d : Input p) (hd : (airline p).accepts d) (x : Rule p)
    (hx : (airline p).feasible d x) :
    (submitted p).feasible d (clip d x) ∧ Same d x (clip d x) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro t
    refine ⟨fun w v h => clip_causal d x hx t w v h.2.2,?_⟩
    intro j
    exact Measurable.ite (valid_meas.inter (clip_meas d x hx t (show @MeasurableSet
      (Action p) ⊤ {some j} by trivial))) measurable_const measurable_const
  · intro w t i _
    simp only [selection]
    apply le_sub_iff_add_le.mpr
    apply le_trans _ (total d hd x w i)
    let a := fun u => Seats d i ((clip d x).accept u w)
    have eq : a t = ∑ u, if t=u then a u else 0 := by simp
    change a t + (∑ u, if u>t then a u else 0) ≤ ∑ u, a u
    rw [eq, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro u _
    by_cases hu : t=u
    · subst u; simp
    · rw [if_neg hu,zero_add]
      split
      · exact le_rfl
      · exact nn _ _ _
  · intro w i _
    simp only [selection]
    exact total d hd x w i
  · filter_upwards [hx.2] with w hw
    intro t
    exact (if_pos (show fitsNow d x t w from fun i => (hw i).2 t)).symm
def onPaths (p : GParam) (m : ModelJudge.Model (Input p) (Rule p) ℝ) :
    ModelJudge.Model (Input p) (Rule p → Prop) ℝ where
  Raw := m.Raw
  accepts := m.accepts
  feasible := m.feasible
  observe := fun d x => Same d (m.observe d x)
  value := m.value
  sense := m.sense
theorem obs (d : Input p) (x y : Rule p) (h : Same d x y) :
    Same d x = Same d y := by
  funext z
  apply propext
  constructor
  · intro o
    filter_upwards [h,o] with w hw ow
    exact fun t => (hw t).symm.trans (ow t)
  · intro o
    filter_upwards [h,o] with w hw ow
    exact fun t => (hw t).trans (ow t)
end Booking
open Booking

-- policyClass, current, cumulative and attain on a given joint law.
-- Transport the optimising policy itself, keeping its actions a.s.
theorem implement (p : GParam) (d : GInput p) (hd : (gold p).accepts d) (x : Rule p)
    (hx : (submitted p).feasible d x)
    (opt : ∀ z, (submitted p).feasible d z → (submitted p).value d z ≤ (submitted p).value d x) :
    (gold p).feasible d (clean x) ∧ Same d (clean x) x ∧
    (gold p).value d (clean x) = (submitted p).value d x ∧
    ∀ y, (gold p).feasible d y → (gold p).value d y ≤ (gold p).value d (clean x) := by
  have ha := previous p d hd
  obtain ⟨h,e⟩ := backwards d ha x hx
  refine ⟨h,e,val d _ _ e,?_⟩
  intro y hy
  obtain ⟨g,t⟩ := forward d ha y hy
  exact ((val d _ _ t).trans_le (opt _ g)).trans_eq (val d _ _ e).symm
-- accept, reject, threshold, ruleDomain. All actions including alternatives
-- with zero fare are compared. Bound on continuation comes from values.
def thresholdRule {J : Type} [DecidableEq J] (fit : J → Prop) (C : Option J → ℝ)
    (j : J) (a : ℝ) : Option J :=
  if fit j ∧ 0 < a ∧ C none-C (some j) ≤ a then some j else none
def scoreAt {J : Type} [DecidableEq J] (C : Option J → ℝ)
    (j : J) (a : ℝ) (u : Option J) := (if u=some j then a else 0)+C u
theorem argmax {J : Type} [DecidableEq J] (fit : J → Prop) (C : Option J → ℝ)
    (j : J) (a : ℝ) (mono : ∀ k, fit k → C (some k) ≤ C none)
    (u : Option J) (hu : ∀ k, u=some k → fit k) :
    scoreAt C j a u ≤ scoreAt C j a (thresholdRule fit C j a) := by
  unfold thresholdRule
  split
  · rename_i h
    have h₀ := h.2.2
    cases u with
    | none => simp [scoreAt]; linarith
    | some k =>
      by_cases eq : k=j
      · subst k
        exact le_rfl
      · simp [scoreAt,eq]
        linarith [mono k (hu _ rfl)]
  · rename_i h
    cases u with
    | none => exact le_rfl
    | some k =>
      have f := hu k rfl
      have b := mono k f
      by_cases eq : k=j
      · subst k
        simp [scoreAt]
        by_contra! bad
        exact h ⟨f, by linarith, by linarith⟩
      · simpa [scoreAt,eq] using b
#print axioms implement
#print axioms argmax
end
namespace FareAudit
noncomputable section
open MeasureTheory intervalIntegral
open scoped Interval
-- Exact two-part uniform expectation, before dividing by interval width.
-- Below the cutoff reject and get R; above it get the observed fare plus A.
def splitPay (l u t R A : ℝ) := (t-l)*R + (u^2-t^2)/2 + (u-t)*A
theorem integrate (l u t R A : ℝ) :
    (∫ _r in l..t, R) + (∫ r in t..u, r+A) = splitPay l u t R A := by
  rw [intervalIntegral.integral_add
      ((show Continuous (fun r : ℝ => r) from continuous_id).intervalIntegrable _ _)
      ((show Continuous (fun _ : ℝ => A) from continuous_const).intervalIntegrable _ _),
      intervalIntegral.integral_const,intervalIntegral.integral_const,integral_id]
  simp only [splitPay,smul_eq_mul]
  ring
-- One leg, two seats. At t=1 a single booking U[0,2]. At t=2 a single
-- booking U[1/2,3/2]. At t=3 one- and two-person bookings each have
-- probability 1/2 with independent conditional fares U[0,3].
-- With two seats remaining at t=2, take both singles (value 2).
-- With one seat remaining reject to earn 1 tomorrow, accept to earn r.
def mid (z : ℝ) := splitPay (1/2) (3/2) z 1 0
def actual (x y z : ℝ) :=
  (splitPay 0 3 x 2 (mid z) + splitPay 0 3 y 2 0)/6
def clipTo (l u x : ℝ) := max l (min u x)
theorem interior (l u x t : ℝ) (h₁ : l<t) (h₂ : t<u) (e : clipTo l u x=t) : x=t := by
  unfold clipTo at e
  rw [max_def] at e
  split at e
  · rw [min_def] at e
    split at e <;> linarith
  · linarith
theorem exactLoss (x y z : ℝ) :
    actual (7/8) 2 1 - actual x y z =
      (x-7/8)^2/12 + (y-2)^2/12 + (3-x)*(z-1)^2/12 := by
  unfold actual mid splitPay
  ring
theorem optimalRequires (x y z : ℝ) (h : x≤3)
    (pay : actual (7/8) 2 1 ≤ actual x y z) : x=7/8 ∧ y=2 ∧ z=1 := by
  have gap := exactLoss x y z
  have nn := mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (z-1))
  have e : (x-7/8)^2=0 := by linarith [sq_nonneg (x-7/8),sq_nonneg (y-2)]
  have hx := sub_eq_zero.mp (sq_eq_zero_iff.mp e)
  have f : (y-2)^2=0 := by linarith [sq_nonneg (x-7/8),sq_nonneg (y-2)]
  have hy := sub_eq_zero.mp (sq_eq_zero_iff.mp f)
  rw [hx,hy] at gap pay
  have g : (z-1)^2=0 := by linarith [sq_nonneg (z-1)]
  exact ⟨hx,hy,sub_eq_zero.mp (sq_eq_zero_iff.mp g)⟩
-- Manuscript mixture, integral, gain, bellman, threshold, accept.
-- m is any continuation from the final single; allow any new b>0
-- and probability p for the middle single, even p<1. No fictitious
-- two-person requests are introduced when the input has none.
def upside (m b : ℝ) := if m<b then (b-m)^2/(2*b) else 0
def pairValue (m b p : ℝ) := m+p*b/2
def singleValue (m b p : ℝ) := m+p*upside m b
def realizedRevenue (m b p : ℝ) :=
  actual (clipTo 0 3 (pairValue m b p - singleValue m b p))
    (clipTo 0 3 (pairValue m b p)) (clipTo (1/2) (3/2) m)
theorem noUniformPolicy (m b p : ℝ) (hb : 0<b) (hp : p≤1) :
    realizedRevenue m b p < actual (7/8) 2 1 := by
  by_contra! he
  obtain ⟨ex,ey,ez⟩ := optimalRequires _ _ _
    (show clipTo 0 3 (pairValue m b p-singleValue m b p) ≤ 3 from
      max_le (by norm_num) (min_le_left _ _)) he
  have hm := interior _ _ _ _ (by norm_num) (by norm_num) ez
  have hx := interior _ _ _ _ (by norm_num) (by norm_num) ex
  have hy := interior _ _ _ _ (by norm_num) (by norm_num) ey
  subst m
  rw [hy] at hx
  unfold pairValue at hy
  have eq : p*b=2 := by linarith
  have lb : 2 ≤ b := by nlinarith
  unfold singleValue upside at hx
  rw [if_pos (show 1<b by linarith)] at hx
  have g : p*((b-1)^2/(2*b)) = 1/8 := by linarith
  rw [←mul_div_assoc] at g
  have mul := (div_eq_iff (show 2*b≠0 by positivity)).mp g
  have impossible : 2*(b-1)^2 = b^2/4 := by
    calc
      2*(b-1)^2 = (p*(b-1)^2)*b := by calc
        _ = (p*b)*(b-1)^2 := by rw [eq]
        _ = _ := by ring
      _ = b^2/4 := by rw [mul]; ring
  nlinarith [sq_nonneg (b-2)]
#print axioms integrate
#print axioms exactLoss
#print axioms noUniformPolicy
end
end FareAudit

theorem r29checked (p : GParam) : (WholeReference.model p).sense = (submitted p).sense ∧
    ∀ d : GInput p, (WholeReference.model p).accepts d → ∀ v : ℝ,
      (∃ x, (WholeReference.model p).feasible d x ∧ (WholeReference.model p).value d x = v) ↔
       ∃ y, (submitted p).feasible d y ∧ (submitted p).value d y = v := by
  refine ⟨rfl, ?_⟩
  intro d hd v
  have ha := previous p d hd
  constructor
  · rintro ⟨x,hx,h⟩
    obtain ⟨g,e⟩ := Booking.forward d ha x hx
    exact ⟨_,g,(Booking.val d _ _ e).symm.trans h⟩
  · rintro ⟨y,hy,h⟩
    obtain ⟨g,e⟩ := Booking.backwards d ha y hy
    exact ⟨_,g,(Booking.val d _ _ e).trans h⟩

#print axioms r29checked
