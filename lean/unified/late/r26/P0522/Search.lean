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


noncomputable section
namespace RegretAudit
open WholeReference Set
variable {p : Parameter} (d : Input p)
-- Both statements use the same price-and-demand history and the same
-- underlying class of admissible policies. The final paragraph of the
-- reference supplies the revenue and relative-regret bounds explicitly.
def relative (x : Plan p) (c : p.Curve) :=
  (d.benchmark c - revenue d x c) / d.benchmark c
def paperWorst (x : Plan p) := sSup (Set.range (relative d x))
def checked (x : Plan p) (r : ℝ) := 0 ≤ r ∧ r ≤ 1 ∧ upper d x r
theorem normalized (x : Plan p) (hw : within d x) (c : p.Curve) :
    relative d x c = 1 - revenue d x c / d.benchmark c := by
  unfold relative
  rw [sub_div,div_self (ne_of_gt (hw c).1)]

theorem tightest (x : Plan p) (hw : within d x) (c : p.Curve) :
    IsLeast {r | checked d x r} (paperWorst d x) := by
  have ha (j : p.Curve) : relative d x j ∈ Icc 0 1 := by
    rw [normalized d x hw j]
    exact ⟨sub_nonneg.mpr ((div_le_one (hw j).1).mpr (hw j).2.2),
      sub_le_self _ (div_nonneg (hw j).2.1 (hw j).1.le)⟩
  have hb : BddAbove (Set.range (relative d x)) := by
    refine ⟨1,?_⟩
    rintro _ ⟨j,rfl⟩
    exact (ha j).2
  have hn : (Set.range (relative d x)).Nonempty := ⟨_,Set.mem_range_self c⟩
  have hp (j : p.Curve) : relative d x j ≤ paperWorst d x :=
    le_csSup hb (Set.mem_range_self j)
  refine ⟨⟨(ha c).1.trans (hp c),?_,?_⟩,?_⟩
  · apply csSup_le hn
    rintro _ ⟨j,rfl⟩
    exact (ha j).2
  · intro j
    rw [← normalized d x hw j]
    exact hp j
  intro r hr
  apply csSup_le hn
  rintro _ ⟨j,rfl⟩
  rw [normalized d x hw j]
  exact hr.2.2 j

-- Lower sets record the infimum even if there is no optimal policy.
def admissibleValues (A : Set (Plan p)) := paperWorst d '' A
def submittedValues (A : Set (Plan p)) :=
  {r | ∃ x ∈ A, checked d x r}
theorem allLowerBounds (A : Set (Plan p)) (hA : ∀ x ∈ A, within d x) (c : p.Curve) :
    lowerBounds (admissibleValues d A) = lowerBounds (submittedValues d A) := by
  ext v
  constructor
  · intro h r hr
    obtain ⟨x,hx,hc⟩ := hr
    exact (h (show paperWorst d x ∈ admissibleValues d A from ⟨x,hx,rfl⟩)).trans
      ((tightest d x (hA x hx) c).2 hc)
  intro h r hr
  obtain ⟨x,hx,rfl⟩ := hr
  exact h (show paperWorst d x ∈ submittedValues d A from
    ⟨x,hx,(tightest d x (hA x hx) c).1⟩)

theorem optimizers (A : Set (Plan p)) (hA : ∀ x ∈ A, within d x)
    (c : p.Curve) (x : Plan p) (hx : x ∈ A) :
    IsLeast (admissibleValues d A) (paperWorst d x) ↔
      ∃ r, checked d x r ∧ IsLeast (submittedValues d A) r := by
  constructor
  · intro h
    have h1 := (tightest d x (hA x hx) c).1
    refine ⟨_,h1,⟨x,hx,h1⟩,?_⟩
    rw [← allLowerBounds d A hA c]
    exact h.2
  rintro ⟨r,hc,_,hr⟩
  refine ⟨⟨x,hx,rfl⟩,?_⟩
  rw [allLowerBounds d A hA c]
  exact fun _ hv => ((tightest d x (hA x hx) c).2 hc).trans (hr hv)
#print axioms normalized
#print axioms tightest
#print axioms allLowerBounds
#print axioms optimizers
end RegretAudit
end


noncomputable section
namespace RegretAudit.Stock
open WholeReference RegretAudit MeasureTheory Set
open scoped BigOperators
variable {p : Parameter} [inst : MeasurableSpace p.Omega]
variable (d : Input p) (x : Plan p)
-- Zero encodes the no-sale action, disjoint from the positive price interval.
def sales (c : p.Curve) (w : p.Omega) (t : ℝ) :=
  d.poisson w (∫ s in Ioc 0 t, intensity d c (x.post c w s))
def allowed :=
  ∀ c w t, t ∈ Icc 0 d.horizon → action d (x.post c w t)
def prices :=
  ∀ c w t, t ∈ Icc 0 d.horizon →
    x.post c w t = 0 ∨ (d.low ≤ x.post c w t ∧ x.post c w t ≤ d.high)
def volumeSold (c : p.Curve) (w : p.Omega) (s : ℕ → ℝ) (n : ℕ) :=
  ∑ k in Finset.range n, (sales d x c w (s (k+1)) - sales d x c w (s k))
def partition (T : ℝ) (s : ℕ → ℝ) (n : ℕ) :=
  s 0 = 0 ∧ s n = T ∧ Monotone s
theorem telescopes (c : p.Curve) (w : p.Omega) (s : ℕ → ℝ) (n : ℕ) :
    volumeSold d x c w s n = sales d x c w (s n) - sales d x c w (s 0) := by
  unfold volumeSold
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    ring
theorem allPartitions (c : p.Curve) (w : p.Omega)
    (h0 : d.poisson w 0 = 0) (s : ℕ → ℝ) (n : ℕ) (hp : partition d.horizon s n) :
    volumeSold d x c w s n = sales d x c w d.horizon := by
  have hz : sales d x c w 0 = 0 := by simp [sales,h0]
  rw [telescopes,hp.1,hp.2.1,hz,sub_zero]

variable (P : p.Curve → @Measure p.Omega inst)
def admissible := allowed d x ∧ ∀ c, ∀ᵐ w ∂P c,
  sales d x c w d.horizon ≤ d.inventory
def paper := prices d x ∧ ∀ c, ∀ᵐ w ∂P c, ∀ s n,
    partition d.horizon s n → volumeSold d x c w s n ≤ d.inventory
-- Covers the common clock-law assumptions including null exceptional paths.
def primitive := 0 < d.horizon ∧ ∀ c, ∀ᵐ w ∂P c, d.poisson w 0 = 0
theorem admissiblePolicies (hp : primitive d P) :
    paper d x P ↔ admissible d x P := by
  have hs : partition d.horizon (fun k => (k:ℝ) * d.horizon) 1 := by
    refine ⟨by simp,by simp,?_⟩
    intro i j h
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hp.1.le
  constructor
  · rintro ⟨ha,hb⟩
    refine ⟨ha,?_⟩
    intro c
    filter_upwards [hp.2 c,hb c] with w h0 hw
    rw [← allPartitions d x c w h0 _ _ hs]
    exact hw _ _ hs
  rintro ⟨ha,hb⟩
  refine ⟨ha,?_⟩
  intro c
  filter_upwards [hp.2 c,hb c] with w h0 hw
  intro s n h
  rw [allPartitions d x c w h0 s n h]
  exact hw

def policySet (common : Set (Plan p)) (direct : Bool) :=
  {y | y ∈ common ∧ (if direct then paper d y P else admissible d y P)}
theorem originalMinimax (common : Set (Plan p)) (hp : primitive d P)
    (c : p.Curve) (h : ∀ y ∈ policySet d P common true, within d y) :
    lowerBounds (admissibleValues d (policySet d P common true)) =
      lowerBounds (submittedValues d (policySet d P common false)) := by
  have he : policySet d P common true = policySet d P common false := by
    ext y
    simp only [policySet,Set.mem_setOf_eq,if_true,Bool.false_eq_true,if_false,
      admissiblePolicies d y P hp]
  rw [allLowerBounds d _ h c,he]
#print axioms telescopes
#print axioms allPartitions
#print axioms admissiblePolicies
#print axioms originalMinimax
end RegretAudit.Stock
end


noncomputable section
namespace RegretAudit.Stock
open WholeReference RegretAudit MeasureTheory Set
variable {p : Parameter} (d : Input p)
-- Exact strict price-and-demand histories. Not a demand-only filtration.
abbrev Past26 (t : ℝ) := Ico (0:ℝ) t → ℝ × ℝ
def observe26 (y : Plan p) (t : ℝ) (c : p.Curve) (w : p.Omega) : Past26 t :=
  fun h => (y.post c w h.val, sales d y c w h.val)
def causal26 (y : Plan p) :=
  ∀ t ∈ Icc 0 d.horizon, ∀ c w j z,
    observe26 d y t c w = observe26 d y t j z → y.post c w t = y.post j z t
def executable26 (y : Plan p) :=
  ∃ f : (t : ℝ) → Past26 t → ℝ, ∀ t ∈ Icc 0 d.horizon, ∀ c w,
    y.post c w t = f t (observe26 d y t c w)
theorem exactHistory26 (y : Plan p) : causal26 d y ↔ executable26 d y := by
  classical
  constructor
  · intro h
    let ok := fun (t : ℝ) (a : Past26 t) (r : ℝ) =>
      ∃ c w, observe26 d y t c w = a ∧ y.post c w t = r
    refine ⟨fun t a => if h : ∃ r, ok t a r then Classical.choose h else 0,?_⟩
    intro t ht c w
    have hx : ∃ r, ok t (observe26 d y t c w) r := ⟨_,c,w,rfl,rfl⟩
    simp only [dif_pos hx]
    obtain ⟨j,z,he,hr⟩ := Classical.choose_spec hx
    exact (h t ht c w j z he.symm).trans hr
  · rintro ⟨f,h⟩ t ht c w j z e
    rw [h t ht c w,h t ht j z,e]
variable [inst : MeasurableSpace p.Omega] (P : p.Curve → @Measure p.Omega inst)
-- The final line of the reference gives the two revenue bounds. Record
-- them explicitly on both sides instead of assuming them as a free lemma.
def raw26 (A : Set (Plan p)) := {y | y ∈ A ∧ causal26 d y ∧ paper d y P ∧ within d y}
def code26 (A : Set (Plan p)) :=
  {y | y ∈ A ∧ executable26 d y ∧ admissible d y P ∧ within d y}
theorem exactDomain26 (A : Set (Plan p)) (hp : primitive d P) :
    raw26 d P A = code26 d P A := by
  ext y
  simp only [raw26,code26,mem_setOf_eq,exactHistory26,admissiblePolicies d y P hp]
theorem complete26 (A : Set (Plan p)) (hp : primitive d P) (c : p.Curve) :
    lowerBounds (admissibleValues d (raw26 d P A)) =
      lowerBounds (submittedValues d (code26 d P A)) ∧
    ∀ x, (x ∈ raw26 d P A ∧ IsLeast (admissibleValues d (raw26 d P A)) (paperWorst d x)) ↔
      (x ∈ code26 d P A ∧ ∃ r, checked d x r ∧ IsLeast (submittedValues d (code26 d P A)) r) := by
  rw [exactDomain26 d P A hp]
  have hw : ∀ y ∈ code26 d P A, within d y := fun _ h => h.2.2.2
  exact ⟨allLowerBounds d _ hw c,fun x => and_congr_right (fun hx => optimizers d _ hw c x hx)⟩
#print axioms exactHistory26
#print axioms exactDomain26
#print axioms complete26
end RegretAudit.Stock
end