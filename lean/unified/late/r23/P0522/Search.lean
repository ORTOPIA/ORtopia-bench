import InterfaceTest
import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
open WholeReference
noncomputable section
namespace RegretAudit
-- Test the old separating example r > 1 against minimization, not equality
-- of the epigraphs. This lemma has the revenue bounds as explicit hypotheses.
def within {p : Parameter} (d : Input p) (x : Plan p) :=
  ∀ c, 0 < d.benchmark c ∧ 0 ≤ revenue d x c ∧ revenue d x c ≤ d.benchmark c
theorem noLossFromClipping {p : Parameter} (d : Input p) (x : Plan p)
    (c : p.Curve) (h : within d x) (r : ℝ) (hr : upper d x r) :
    ∃ s, 0 ≤ s ∧ s ≤ 1 ∧ upper d x s ∧ s ≤ r := by
  have h0 : 0 ≤ r := le_trans (sub_nonneg.mpr ((div_le_one (h c).1).mpr (h c).2.2)) (hr c)
  refine ⟨min 1 r,le_min zero_le_one h0,min_le_left _ _,?_,min_le_right _ _⟩
  intro a
  exact le_min (sub_le_self _ (div_nonneg (h a).2.1 (h a).1.le)) (hr a)
-- Probe a second, independent edge: the submitted history test compares
-- strict prefixes of demand AND prices. This does not guarantee that the
-- recursion is executable from the observed counts.
def quote (flag : Bool) (t : ℝ) := 1 + (if flag then 2 else 1)*t
def replay (f : ℝ → ℝ) (t : ℝ) := if t = 0 then 1 else 2*f (t/2)-1
theorem selfReads (a : Bool) (t : ℝ) : quote a t = replay (quote a) t := by
  unfold replay
  by_cases h : t = 0
  · subst t; simp [quote]
  · rw [if_neg h]
    unfold quote
    ring
theorem ambiguity :
    (∀ a : Bool, quote a 0 = 1 ∧ ∀ t ∈ Set.Icc (0:ℝ) 1,
      1 ≤ quote a t ∧ quote a t ≤ 3 ∧ quote a t = replay (quote a) t) ∧
    (∀ a b : Bool, ∀ t : ℝ, 0 ≤ t →
      (∀ s, 0 ≤ s → s < t → quote a s = quote b s) → quote a t = quote b t) ∧
    quote false 1 ≠ quote true 1 ∧
    ¬∃ f : ℝ → (ℝ → ℝ) → ℝ, ∀ a : Bool, f 1 (fun _ => 0) = quote a 1 := by
  refine ⟨?_,?_,by norm_num [quote],?_⟩
  · intro a
    refine ⟨by simp [quote],?_⟩
    intro t ht
    exact ⟨by cases a <;> simp [quote] <;> linarith [ht.1],
      by cases a <;> simp [quote] <;> linarith [ht.2],selfReads a t⟩
  · intro a b t ht h
    rcases ht.eq_or_lt with e|e
    · rw [←e];simp [quote]
    rw [selfReads a t,selfReads b t]
    unfold replay
    rw [h (t/2) (by linarith) (by linarith)]
  · rintro ⟨f,h⟩
    have eq := (h false).symm.trans (h true)
    norm_num [quote] at eq
#print axioms noLossFromClipping
#print axioms ambiguity
end RegretAudit
end

noncomputable section
namespace RegretAudit
open WholeReference MeasureTheory Set
open scoped ENNReal
attribute [local instance] Classical.propDecidable
variable {p : Parameter} (d : Input p)
def action (a : ℝ) := a = 0 ∨ a ∈ Icc d.low d.high
def intensity (c : p.Curve) (a : ℝ) := if a = 0 then 0 else d.demand c a
def yieldRate (c : p.Curve) (a : ℝ) := a * intensity d c a
def clock := volume.restrict (Icc (0:ℝ) d.horizon)
def fullInfo (c : p.Curve) :=
  {v | ∃ q : ℝ → ℝ, Measurable q ∧ (∀ t ∈ Icc 0 d.horizon, action d (q t)) ∧
    Integrable (fun t => intensity d c (q t)) (clock d) ∧
    Integrable (fun t => yieldRate d c (q t)) (clock d) ∧
    (∫ t, intensity d c (q t) ∂clock d) ≤ d.inventory ∧
    (∫ t, yieldRate d c (q t) ∂clock d) = v}
def benchmark (c : p.Curve) := sSup (fullInfo d c)
-- The same resource dual applies to deterministic time and to expected
-- occupation of prices. No upper bound on policy revenue is postulated.
structure Support (c : p.Curve) where
  a : ℝ
  b : ℝ
  nn : 0 ≤ b
  majorize : ∀ x, action d x → yieldRate d c x ≤ a + b*intensity d c x
  tightSchedule : a*d.horizon+b*d.inventory ∈ fullInfo d c
  positive : 0 < a*d.horizon+b*d.inventory

theorem dualBound (c : p.Curve) (z : Support d c) (μ : Measure ℝ)
    [IsFiniteMeasure μ] (hm : (μ univ).toReal = d.horizon)
    (q : ℝ → ℝ) (ha : ∀ᵐ t ∂μ, action d (q t))
    (hi : Integrable (fun t => intensity d c (q t)) μ)
    (hr : Integrable (fun t => yieldRate d c (q t)) μ)
    (hs : (∫ t, intensity d c (q t) ∂μ) ≤ d.inventory) :
    (∫ t, yieldRate d c (q t) ∂μ) ≤ z.a*d.horizon+z.b*d.inventory := by
  have h : (∫ t, yieldRate d c (q t) ∂μ) ≤
      ∫ t, z.a + z.b*intensity d c (q t) ∂μ := by
    apply integral_mono_ae hr ((integrable_const _).add (hi.const_mul z.b))
    filter_upwards [ha] with t ht
    exact z.majorize _ ht
  rw [integral_add (integrable_const _) (hi.const_mul z.b),integral_mul_left,
    integral_const,smul_eq_mul,hm,mul_comm d.horizon] at h
  exact h.trans (add_le_add_left (mul_le_mul_of_nonneg_left hs z.nn) _)

theorem benchmarkExact (ht : 0 < d.horizon) (c : p.Curve) (z : Support d c) :
    benchmark d c = z.a*d.horizon+z.b*d.inventory := by
  apply IsGreatest.csSup_eq
  refine ⟨z.tightSchedule,?_⟩
  rintro _ ⟨q,_,ha,hi,hr,hs,rfl⟩
  have hm : ((clock d) univ).toReal = d.horizon := by
    simp [clock,Real.volume_Icc,ht.le]
  letI : IsFiniteMeasure (clock d) := ⟨by simp [clock,Real.volume_Icc]⟩
  apply dualBound d c z (clock d) hm q _ hi hr hs
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=d.horizon))] with t ht'
  exact ha t ht'

-- ν is expected time spent at each price. Sales and receipts use the
-- compensator pair; stock limits expected total sales.
structure Exposure (x : Plan p) (c : p.Curve) where
  ν : Measure ℝ
  finite : IsFiniteMeasure ν
  mass : (ν univ).toReal = d.horizon
  prices : ∀ᵐ a ∂ν, action d a
  nonnegative : ∀ a, action d a → 0 ≤ a ∧ 0 ≤ intensity d c a
  sales : Integrable (intensity d c) ν
  income : Integrable (yieldRate d c) ν
  stock : (∫ a, intensity d c a ∂ν) ≤ d.inventory
  compensated : revenue d x c = ∫ a, yieldRate d c a ∂ν

theorem certified (ht : 0 < d.horizon) (x : Plan p)
    (z : ∀ c, Support d c) (e : ∀ c, Exposure d x c)
    (h : ∀ c, d.benchmark c = benchmark d c) : within d x := by
  intro c
  letI := (e c).finite
  rw [h,benchmarkExact _ ht c (z c),(e c).compensated]
  refine ⟨(z c).positive,?_,dualBound d c (z c) (e c).ν (e c).mass id
    (e c).prices (e c).sales (e c).income (e c).stock⟩
  apply integral_nonneg_of_ae
  filter_upwards [(e c).prices] with a ha
  exact mul_nonneg ((e c).nonnegative a ha).1 ((e c).nonnegative a ha).2

def worst (x : Plan p) := sSup (Set.range (fun c => 1 - revenue d x c / d.benchmark c))
theorem epigraph (ht : 0 < d.horizon) (x : Plan p) (c : p.Curve)
    (z : ∀ j, Support d j) (e : ∀ j, Exposure d x j)
    (h : ∀ j, d.benchmark j = benchmark d j) :
    IsLeast {r | upper d x r ∧ 0 ≤ r ∧ r ≤ 1} (worst d x) ∧
    IsLeast {r | upper d x r} (worst d x) := by
  have hw := certified d ht x z e h
  let f := fun j => 1 - revenue d x j / d.benchmark j
  have hf (j : p.Curve) : f j ≤ 1 :=
    sub_le_self _ (div_nonneg (hw j).2.1 (hw j).1.le)
  have hb : BddAbove (Set.range f) := by
    refine ⟨1,?_⟩
    rintro _ ⟨j,rfl⟩
    exact hf j
  have he : upper d x (worst d x) := fun j => le_csSup hb (Set.mem_range_self j)
  have hl (r : ℝ) (hr : upper d x r) : worst d x ≤ r := by
    apply csSup_le (show (Set.range f).Nonempty from ⟨f c,Set.mem_range_self c⟩)
    rintro _ ⟨j,rfl⟩
    exact hr j
  have hn : 0 ≤ worst d x :=
    (sub_nonneg.mpr ((div_le_one (hw c).1).mpr (hw c).2.2)).trans (he c)
  exact ⟨⟨⟨he,hn,hl 1 hf⟩,fun r hr => hl r hr.1⟩,he,fun r => hl r⟩

#print axioms dualBound
#print axioms benchmarkExact
#print axioms certified
#print axioms epigraph
end RegretAudit
end

