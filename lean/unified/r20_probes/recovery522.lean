import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.MeasureTheory.Constructions.Prod.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp

import Submission
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Regret39
open WholeReference Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
open Classical
attribute [local instance] Classical.propDecidable

-- Price path regularity in the manuscript. Time measurability follows
-- from the right limits, independently of any stochastic filtration.
def timeMeas (T : ℝ) (q : ℝ → ℝ) := Measurable (fun t : Icc 0 T => q t)
def regular (T : ℝ) (q : ℝ → ℝ) :=
  (∀ t ∈ Icc 0 T, ContinuousWithinAt q (Icc t T) t) ∧
  (∀ t ∈ Ioc 0 T, ∃ y, Tendsto q (𝓝[<] t) (𝓝 y))

theorem measurable {T : ℝ} {q : ℝ → ℝ} (h : regular T q) : timeMeas T q := by
  let grid (n : ℕ) (t : Icc 0 T) := min T ((⌈(t : ℝ) * (n+1 : ℝ)⌉ : ℝ) / (n+1))
  have hm (n : ℕ) : Measurable (fun t : Icc 0 T => q (grid n t)) := by
    have hu : Measurable (fun t : Icc 0 T => ⌈(t : ℝ)*(n+1 : ℝ)⌉) :=
      (measurable_subtype_coe.mul_const _).ceil
    exact (measurable_of_countable (fun i : ℤ => q (min T ((i : ℝ)/(n+1))))).comp hu
  apply measurable_of_tendsto_metrizable hm
  apply tendsto_pi_nhds.mpr
  intro t
  have pos (n : ℕ) : 0 < (n : ℝ)+1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one
  have lo (n : ℕ) : (t : ℝ) ≤ grid n t :=
    le_min t.property.2 ((le_div_iff (pos n)).mpr (Int.le_ceil _))
  have hi (n : ℕ) : grid n t ≤ (t : ℝ) + 1 / (n+1) := by
    apply le_trans (min_le_right _ _)
    rw [div_le_iff (pos n),add_mul,div_mul_cancel₀ (1 : ℝ) (ne_of_gt (pos n))]
    exact (Int.ceil_lt_add_one _).le
  have lim : Tendsto (fun n : ℕ => (t : ℝ) + 1/(n+1)) atTop (𝓝 (t : ℝ)) := by
    simpa only [add_zero] using tendsto_const_nhds (x:=(t : ℝ)) |>.add
      tendsto_one_div_add_atTop_nhds_zero_nat
  apply (h.1 _ t.property).tendsto.comp (f:=fun n => grid n t)
  exact tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim lo hi,
      eventually_of_forall fun n => ⟨lo n,min_le_left _ _⟩⟩

variable {p : Parameter}

-- Restore the public price path operators. All demand, sales, integral,
-- probability and cost inputs are shared by the two models.
def data (d : Input p) := {d with cadlag := regular, measurable := timeMeas}

def sold (d : Input p) (x : Plan p) (c : p.Curve) (w : p.Omega) (t : ℝ) : ℝ :=
  d.poisson w (d.integral t fun s =>
    if x.post c w s = 0 then 0 else d.demand c (x.post c w s))

-- Eq. (1)-(3) and nonanticipation in mathematical_model.tex.  Compare
-- exactly the past prices AND sales, including across different curves.
def policy (d : Input p) (x : Plan p) :=
  (∀ c w, regular d.horizon (x.post c w) ∧
    ∀ t ∈ Icc 0 d.horizon, x.post c w t ∈ Icc d.low d.high ∨ x.post c w t = 0) ∧
  (∀ t ∈ Icc 0 d.horizon, ∀ c w j z,
    (∀ s ∈ Ico 0 t, (x.post c w s,sold d x c w s) = (x.post j z s,sold d x j z s)) →
       x.post c w t = x.post j z t) ∧
  ∀ c, d.almostSure (fun w => sold d x c w d.horizon ≤ d.inventory)

-- The last sentence following (5) in the reference explicitly states this
-- for all admissible policies. It is not an additional constraint on x.
def relative (d : Input p) (x : Plan p) (c : p.Curve) :=
  1 - revenue d x c / d.benchmark c
def lastSentence (d : Input p) : Prop :=
  ∀ x, policy d x → ∀ c, revenue d x c ≤ d.benchmark c ∧ relative d x c ∈ Icc 0 1
def worst (d : Input p) (x : Plan p) := sSup (Set.range (relative d x))

def manuscript (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => (model p).accepts (data d)
  feasible := policy
  observe := fun _ x => x
  value := worst
  sense := .min

theorem rows (d : Input p) (hd : (manuscript p).accepts d) (x : Plan p) (r : ℝ) :
    (submitted p).feasible (data d) (x,r) ↔
    policy d x ∧ (∀ c, revenue d x c ≤ d.benchmark c ∧ relative d x c ∈ Icc 0 1) ∧
      r ∈ Icc (0:ℝ) 1 ∧ (∀ c, relative d x c ≤ r) := by
  obtain ⟨_,_,_,_,_,_,_,_,⟨c0,_⟩,_,_,_,_,_,_,hb⟩ := hd
  constructor
  · intro h
    refine ⟨⟨?_,?_,?_⟩,?_, (h.2.2.2.2 c0).2.1, ?_⟩
    · intro c w
      exact ⟨(h.1 c w).2.1,fun t ht => Or.symm ((h.1 c w).1.2 t ht)⟩
    · intro t ht c w j z he
      apply (h.1 c w).2.2 j z t
      refine ⟨ht,?_⟩
      intro s hs
      exact ⟨by simpa only [data,sold,ne_eq,ite_not] using
        congrArg Prod.snd (he s hs),congrArg Prod.fst (he s hs)⟩
    · intro c
      simpa only [sold,data,ne_eq,ite_not] using h.2.1 c
    · intro c
      have pos : 0 < d.benchmark c := (hb c).1
      have hv : 0 ≤ revenue d x c ∧ revenue d x c ≤ d.benchmark c := by
        simpa only [revenue,data,ne_eq,ite_not] using (h.2.2.2.2 c).1
      exact ⟨hv.2,sub_nonneg.mpr ((div_le_one pos).mpr hv.2),
        sub_le_self _ (div_nonneg hv.1 pos.le)⟩
    · intro c
      simpa only [relative,revenue,data,ne_eq,ite_not] using (h.2.2.2.2 c).2.2
  · rintro ⟨hp,hw0,hr,hu⟩
    refine ⟨?_,?_,?_,fun c => (hb c).1,?_⟩
    · intro c w
      refine ⟨⟨measurable (hp.1 c w).1,fun t ht => Or.symm ((hp.1 c w).2 t ht)⟩,
        (hp.1 c w).1,?_⟩
      rintro j z t ⟨ht,e⟩
      apply hp.2.1 t ht c w j z
      intro s hs
      exact Prod.ext (e s hs).2 (by simpa only [data,sold,ne_eq,ite_not] using (e s hs).1)
    · intro c
      simpa only [sold,data,ne_eq,ite_not] using hp.2.2 c
    · intro c
      rw [(hb c).2]
      apply congrArg sSup
      apply congrArg Set.range
      funext q
      split_ifs with u v v
      · simp only [ne_eq,ite_not]
      · apply False.elim
        apply v
        refine ⟨⟨u.1,fun t ht => Or.symm (u.2.1 t ht)⟩,?_⟩
        simpa only [ne_eq,ite_not] using u.2.2
      · apply False.elim
        apply u
        refine ⟨v.1.1,fun t ht => Or.symm (v.1.2 t ht),?_⟩
        simpa only [ne_eq,ite_not] using v.2
      · rfl
    · intro c
      have pos : 0 < d.benchmark c := (hb c).1
      have hw := hw0 c
      have hn : 0 ≤ revenue d x c / d.benchmark c := by
        have hh := hw.2.2
        unfold relative at hh
        linarith
      have nonneg : 0 ≤ revenue d x c := by
        simpa only [zero_mul] using (le_div_iff pos).mp hn
      refine ⟨?_,hr,?_⟩
      · simpa only [revenue,data,ne_eq,ite_not] using And.intro nonneg hw.1
      · simpa only [relative,revenue,data,ne_eq,ite_not] using hu c

-- Exact characterization of the unresolved premise. The original
-- epigraph is never required to realize slack values above 1.
theorem necessaryAndSufficient (d : Input p) (hd : (manuscript p).accepts d) :
    lastSentence d ↔
      ∀ x, (manuscript p).feasible d x → ∃ r, (submitted p).feasible (data d) (x,r) := by
  constructor
  · intro h x hx
    exact ⟨1, (rows d hd x 1).mpr
      ⟨hx,h x hx,⟨zero_le_one,le_rfl⟩,fun c => (h x hx c).2.2⟩⟩
  · intro h x hx
    obtain ⟨r,hr⟩ := h x hx
    exact ((rows d hd x r).mp hr).2.1

-- Identity price policies in both directions. A slack epigraph variable
-- can be tightened to the exact worst-case regret without changing prices.
theorem recover (d : Input p) (hd : (manuscript p).accepts d) (bounds : lastSentence d) :
    (manuscript p).sense = (submitted p).sense ∧
    (∀ x, (manuscript p).feasible d x →
      (submitted p).feasible (data d) (x,worst d x) ∧
      (submitted p).value (data d) (x,worst d x) = (manuscript p).value d x) ∧
    (∀ z, (submitted p).feasible (data d) z →
      (manuscript p).feasible d z.1 ∧
      (manuscript p).value d z.1 ≤ (submitted p).value (data d) z) := by
  have neC := hd
  obtain ⟨_,_,_,_,_,_,_,_,⟨c0,_⟩,_⟩ := neC
  have ne (x : Plan p) : (Set.range (relative d x)).Nonempty :=
    ⟨_,Set.mem_range_self c0⟩
  refine ⟨rfl,?_,?_⟩
  · intro x hx
    have hu : ∀ r ∈ Set.range (relative d x), r ≤ 1 := by
      rintro _ ⟨c,rfl⟩
      exact (bounds x hx c).2.2
    have hi (c : p.Curve) : relative d x c ≤ worst d x :=
      le_csSup (show BddAbove (Set.range (relative d x)) from ⟨1,hu⟩) (Set.mem_range_self c)
    exact ⟨(rows d hd x _).mpr
      ⟨hx,bounds x hx,⟨le_trans (bounds x hx c0).2.1 (hi c0),csSup_le (ne x) hu⟩,hi⟩,rfl⟩
  · rintro ⟨x,r⟩ hx
    obtain ⟨hp,_,_,hu⟩ := (rows d hd x r).mp hx
    refine ⟨hp,csSup_le (ne x) ?_⟩
    rintro _ ⟨c,rfl⟩
    exact hu c

end
end Regret39
namespace Pricing40

open WholeReference Regret39 MeasureTheory Set
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6400
open Classical
attribute [local instance] Classical.propDecidable
variable {p : Parameter}

def legal (d : Input p) (a : ℝ) := a ∈ Icc d.low d.high ∨ a = 0
def rate (d : Input p) (c : p.Curve) (a : ℝ) := if a = 0 then 0 else d.demand c a
def load (d : Input p) (c : p.Curve) (a : ℝ) := d.horizon * rate d c a
def mixture (T s a b t : ℝ) := if t ≤ s*T then a else b

theorem durations (T s a b : ℝ) (hT : 0 ≤ T) (hs : s ∈ Icc (0:ℝ) 1) (f : ℝ → ℝ) :
    (∫ t in Ioc 0 T, f (mixture T s a b t)) =
     s * (T*f a) + (1-s)*(T*f b) := by
  have hlo : 0 ≤ s*T := mul_nonneg hs.1 hT
  have hhi : s*T ≤ T := mul_le_of_le_one_left hT hs.2
  have he : (fun t => f (mixture T s a b t)) =
      fun t => (Iic (s*T)).indicator (fun _ => f a - f b) t + f b := by
    funext t
    by_cases h : t ≤ s*T
    · simp [mixture, indicator_of_mem, mem_Iic, h]
    · simp [mixture, indicator_of_not_mem, mem_Iic, h]
  have hi (q : ℝ) : Integrable (fun _ => q) (volume.restrict (Ioc 0 T)) :=
    integrableOn_const.mpr (Or.inr (by simp [Real.volume_Ioc]))
  rw [he,integral_add ((hi _).indicator measurableSet_Iic) (hi _),integral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, inter_comm,Ioc_inter_Iic,inf_eq_right.mpr hhi,
    setIntegral_const,setIntegral_const,Real.volume_Ioc,Real.volume_Ioc,sub_zero,sub_zero,
    ENNReal.toReal_ofReal hT,ENNReal.toReal_ofReal hlo,smul_eq_mul,smul_eq_mul]
  ring

def ordinaryTime (d : Input p) :=
  ∀ T : ℝ, 0 ≤ T → ∀ f : ℝ → ℝ, d.integral T f = ∫ t in Ioc 0 T, f t

-- Every feasible two-price schedule is among the deterministic policies in (5).
-- No attainment of either supremum is needed.
theorem twoPrices (d : Input p) (hd : (manuscript p).accepts d) (time : ordinaryTime d)
    (c : p.Curve) (a b s : ℝ) (ha : legal d a) (hb : legal d b) (hs : s ∈ Icc (0:ℝ) 1)
    (hcap : s*load d c a + (1-s)*load d c b ≤ d.inventory) :
    s*(a*load d c a) + (1-s)*(b*load d c b) ≤ d.benchmark c := by
  obtain ⟨hT,_,_,_,_,_,_,_,_,_,_,_,_,_,_,he⟩ := hd
  change 0 < d.horizon at hT
  let q := mixture d.horizon s a b
  have hm : timeMeas d.horizon q := by
    apply Measurable.ite _ measurable_const measurable_const
    exact measurableSet_Iic.preimage measurable_subtype_coe
  have hq (t : ℝ) (_ : t ∈ Icc 0 d.horizon) : legal d (q t) := by
    dsimp [q,mixture]
    split <;> assumption
  have hi : d.integral d.horizon (fun t => rate d c (q t)) ≤ d.inventory := by
    rw [time _ (le_of_lt hT)]
    refine le_trans (le_of_eq (durations _ _ _ _ hT.le hs (rate d c))) ?_
    exact hcap
  have hj : d.integral d.horizon (fun t => q t * rate d c (q t)) =
      s*(a*load d c a) + (1-s)*(b*load d c b) := by
    rw [time _ (le_of_lt hT)]
    refine (durations _ _ _ _ (le_of_lt hT) hs (fun z => z * rate d c z)).trans ?_
    unfold load
    ring
  have hpos : 0 < d.benchmark c := (he c).1
  have hbench := (he c).2
  simp only [data] at hbench
  rw [← hj,hbench]
  apply le_csSup
  · by_contra h
    rw [Real.sSup_of_not_bddAbove h] at hbench
    exact (ne_of_gt hpos) hbench
  · exact ⟨q,if_pos ⟨hm,hq,hi⟩⟩

-- A one-resource dual certificate, derived only from two-price tests.
-- It also covers inactive inventory limits and the shutoff quote.
theorem supporting (ok : ℝ → Prop) (L : ℝ → ℝ) (X B : ℝ)
    (hx : 0 < X) (zero : ok 0) (off : L 0 = 0)
    (mix : ∀ a b s, ok a → ok b → s ∈ Icc (0:ℝ) 1 →
      s*L a + (1-s)*L b ≤ X → s*(a*L a) + (1-s)*(b*L b) ≤ B) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ a, ok a → a*L a ≤ B + k*(L a - X) := by
  have flat (a : ℝ) (ha : ok a) (hl : L a ≤ X) : a*L a ≤ B := by
    simpa only [one_mul,sub_self,zero_mul,add_zero] using
      mix a a 1 ha ha ⟨zero_le_one,le_rfl⟩ (by simpa using hl)
  let S : Set ℝ := insert 0 {r | ∃ a, ok a ∧ X < L a ∧ r = (a*L a-B)/(L a-X)}
  have nz : (0:ℝ) ∈ S := mem_insert _ _
  have up (b : ℝ) (hb : ok b) (hlo : L b < X) : (B-b*L b)/(X-L b) ∈ upperBounds S := by
    rintro r (rfl|⟨a,ha,hhi,rfl⟩)
    · exact div_nonneg (sub_nonneg.mpr (flat b hb hlo.le)) (sub_nonneg.mpr hlo.le)
    apply (div_le_div_iff (sub_pos.mpr hhi) (sub_pos.mpr hlo)).mpr
    have den : 0 < L a - L b := sub_pos.mpr (hlo.trans hhi)
    let s := (X-L b)/(L a-L b)
    have s0 : s ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hlo.le) den.le,(div_le_one den).mpr (by linarith)⟩
    have cap : s*L a + (1-s)*L b ≤ X := by
      have h : s*(L a-L b) = X-L b := div_mul_cancel₀ _ den.ne'
      linarith
    have h := mul_le_mul_of_nonneg_right (mix a b s ha hb s0 cap) den.le
    have eq : s*(L a-L b) = X-L b := div_mul_cancel₀ _ den.ne'
    have scale : (s*(a*L a) + (1-s)*(b*L b))*(L a-L b) =
        (X-L b)*(a*L a) + (L a-X)*(b*L b) := by
      calc
        _ = s*(L a-L b)*(a*L a) + ((L a-L b)-s*(L a-L b))*(b*L b) := by ring
        _ = _ := by rw [eq]; ring
    rw [scale] at h
    linarith
  have bounded : BddAbove S := ⟨_,up 0 zero (by rw [off]; exact hx)⟩
  refine ⟨sSup S, le_csSup bounded nz, ?_⟩
  intro a ha
  rcases lt_trichotomy (L a) X with h|h|h
  · have u := (le_div_iff (sub_pos.mpr h)).mp (csSup_le ⟨0,nz⟩ (up a ha h))
    linarith
  · simpa only [h,sub_self,mul_zero,add_zero] using flat a ha h.le
  · have mem : (a*L a-B)/(L a-X) ∈ S := Or.inr ⟨a,ha,h,rfl⟩
    have u := (div_le_iff (sub_pos.mpr h)).mp (le_csSup bounded mem)
    linarith

-- Normalize physical time by t = T*u. The truncation only defines the
-- integrand off the support of the uniform law.
def clock : Measure ℝ := volume.restrict (Icc 0 1)
instance : IsProbabilityMeasure clock := by
  constructor
  simp [clock, Real.volume_Icc]

def quote (d : Input p) (x : Plan p) (c : p.Curve) (z : p.Omega × ℝ) :=
  x.post c z.1 (d.horizon * max 0 (min 1 z.2))

variable [MeasurableSpace p.Omega] (μ : Measure p.Omega) [IsProbabilityMeasure μ]

-- The original "demand intensity lambda(p(t))" is expressed in its weak
-- compensator form, tested against bounded measurable marks of the posted
-- predictable price. This specifies a common stochastic operator. It makes
-- no mention of the benchmark, the stock limit, or the regret epigraph.
-- No claim is made that arbitrary opaque clocks that start at 0, or a
-- self-referential price trace alone, imply this law.
def intensity (d : Input p) (x : Plan p) (c : p.Curve) :=
  (∀ᵐ w ∂μ, d.stieltjes d.horizon (fun _ => 1) (sold d x c w) =
                 sold d x c w d.horizon) ∧
  ∀ f : ℝ → ℝ, Measurable f → (∃ K, ∀ a, legal d a → |f a| ≤ K) →
    let mark := fun w => d.stieltjes d.horizon (fun t => f (x.post c w t)) (sold d x c w)
    let flow := fun z => f (quote d x c z) * load d c (quote d x c z)
    Integrable mark μ ∧ Integrable flow (μ.prod clock) ∧
      (∫ w, mark w ∂μ) = ∫ z, flow z ∂(μ.prod clock)

def operators (d : Input p) :=
  ordinaryTime d ∧ (∀ F, d.expect F = ∫ w, F w ∂μ) ∧
    (∀ P, d.almostSure P ↔ ∀ᵐ w ∂μ, P w)

theorem bounds (d : Input p) (hd : (manuscript p).accepts d) (op : operators μ d)
    (x : Plan p) (hx : policy d x) (c : p.Curve) (h : intensity μ d x c) :
    0 ≤ revenue d x c ∧ revenue d x c ≤ d.benchmark c := by
  obtain ⟨k,hk,dual⟩ := supporting (legal d) (load d c) d.inventory (d.benchmark c)
    hd.2.1 (Or.inr rfl) (by simp [load,rate]) (twoPrices d hd op.1 c)
  obtain ⟨hT,_,hL,hH,_,_,_,_,_,_,hr,_⟩ := hd
  change 0 < d.horizon at hT
  change 0 < d.low at hL
  change d.low < d.high at hH
  let Q := quote d x c
  let L := fun z => load d c (Q z)
  let R := fun z => Q z * L z
  let ν := μ.prod clock
  have qa (z) : legal d (Q z) := by
    apply (hx.1 c z.1).2
    exact ⟨mul_nonneg hT.le (le_max_left _ _),mul_le_of_le_one_right hT.le
      (max_le zero_le_one (min_le_left _ _))⟩
  have priceBound (a : ℝ) (ha : legal d a) : |a| ≤ d.high := by
    rcases ha with h0|rfl
    · rw [abs_of_nonneg (hL.le.trans h0.1)]
      exact h0.2
    · rw [abs_zero]
      exact hL.le.trans hH.le
  have R0 (z) : 0 ≤ R z := by
    change 0 ≤ Q z * (d.horizon * (if Q z = 0 then 0 else d.demand c (Q z)))
    split
    · simp
    · rename_i nz
      have ht := (qa z).resolve_right nz
      exact mul_nonneg (hL.le.trans ht.1) (mul_nonneg hT.le (hr c _ ht).1)
  have cap : ∀ᵐ w ∂μ, sold d x c w d.horizon ≤ d.inventory :=
    (op.2.2 _).mp (hx.2.2 c)
  obtain ⟨hi,hl,eq⟩ := h.2 (fun _ => 1) measurable_const ⟨1,fun _ _ => by simp⟩
  simp only [one_mul] at hl eq
  have capacity : (∫ z, L z ∂ν) ≤ d.inventory := by
    refine le_trans eq.symm.le ?_
    have i := integral_mono_ae hi (integrable_const (μ:=μ) d.inventory)
      (show ∀ᵐ w ∂μ, d.stieltjes d.horizon (fun _ => 1) (sold d x c w) ≤ d.inventory from
        (h.1.and cap).mono fun w hp => hp.1.le.trans hp.2)
    simpa using i
  obtain ⟨_,hiR,paid⟩ := h.2 (fun a => a) measurable_id ⟨d.high,priceBound⟩
  have identify : revenue d x c = ∫ z, R z ∂ν := by
    unfold revenue
    rw [op.2.1]
    exact paid
  rw [identify]
  refine ⟨integral_nonneg R0,?_⟩
  let U := fun z => d.benchmark c + k*(L z - d.inventory)
  have hL' : Integrable L ν := hl
  have hR' : Integrable R ν := hiR
  have hconst (v : ℝ) : Integrable (fun _ => v) ν := integrable_const v
  have hdiff : Integrable (fun z => L z - d.inventory) ν := hL'.sub (hconst d.inventory)
  have hU : Integrable U ν := (hconst _).add (hdiff.const_mul k)
  calc
    _ ≤ ∫ z, U z ∂ν := integral_mono hR' hU (fun z => dual (Q z) (qa z))
    _ = d.benchmark c + k*((∫ z, L z ∂ν)-d.inventory) := by
      dsimp only [U]
      rw [integral_add (hconst (d.benchmark c)) (hdiff.const_mul k),integral_mul_left,
          integral_sub hL' (hconst d.inventory)]
      simp
    _ ≤ d.benchmark c := add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos hk (sub_nonpos.mpr capacity))

-- Resolve the probability operators on both sides, for the same observed
-- pricing policy. We do not remove a bad policy from the submission only.
def physical (d : Input p) (x : Plan p) := ∀ c, intensity μ d x c

theorem regret (d : Input p) (hd : (manuscript p).accepts d) (op : operators μ d)
    (x : Plan p) (hx : policy d x) (h : physical μ d x) (c : p.Curve) :
    revenue d x c ≤ d.benchmark c ∧ relative d x c ∈ Icc 0 1 := by
  have hb : 0 < d.benchmark c := (hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 c).1
  obtain ⟨h0,h1⟩ := bounds μ d hd op x hx c (h c)
  exact ⟨h1,sub_nonneg.mpr ((div_le_one hb).mpr h1),sub_le_self _ (div_nonneg h0 hb.le)⟩

theorem recover (d : Input p) (hd : (manuscript p).accepts d) (op : operators μ d) :
    (manuscript p).sense = (submitted p).sense ∧
    (submitted p).accepts (data d) ∧
    (∀ x, (manuscript p).feasible d x ∧ physical μ d x →
      let z := (x,worst d x)
      ((submitted p).feasible (data d) z ∧ physical μ d z.1) ∧
      (submitted p).observe (data d) z = (manuscript p).observe d x ∧
      (submitted p).value (data d) z = (manuscript p).value d x) ∧
    (∀ z, (submitted p).feasible (data d) z ∧ physical μ d z.1 →
      ((manuscript p).feasible d z.1 ∧ physical μ d z.1) ∧
      (manuscript p).observe d z.1 = (submitted p).observe (data d) z ∧
      (manuscript p).value d z.1 ≤ (submitted p).value (data d) z) := by
  obtain ⟨c0,_⟩ := hd.2.2.2.2.2.2.2.2.1
  have ne (x : Plan p) : (Set.range (relative d x)).Nonempty :=
    ⟨_,Set.mem_range_self c0⟩
  refine ⟨rfl, trivial,?_,?_⟩
  · rintro x ⟨hx,h⟩
    have bound := regret μ d hd op x hx h
    have hu : ∀ r ∈ Set.range (relative d x), r ≤ 1 := by
      rintro _ ⟨c,rfl⟩
      exact (bound c).2.2
    have hi (c : p.Curve) : relative d x c ≤ worst d x :=
      le_csSup (show BddAbove (Set.range (relative d x)) from ⟨1,hu⟩) (Set.mem_range_self c)
    exact ⟨⟨(rows d hd x _).mpr
      ⟨hx,bound,⟨le_trans (bound c0).2.1 (hi c0),csSup_le (ne x) hu⟩,hi⟩,h⟩,rfl,rfl⟩
  · rintro ⟨x,r⟩ ⟨hx,h⟩
    obtain ⟨hp,_,_,hu⟩ := (rows d hd x r).mp hx
    refine ⟨⟨hp,h⟩,rfl,csSup_le (ne x) ?_⟩
    rintro _ ⟨c,rfl⟩
    exact hu c

theorem thresholds (d : Input p) (hd : (manuscript p).accepts d) (op : operators μ d)
    (x : Plan p) (v : ℝ) :
    ((manuscript p).feasible d x ∧ physical μ d x ∧ (manuscript p).value d x ≤ v) ↔
    (∃ r : ℝ, (submitted p).feasible (data d) (x,r) ∧ physical μ d x ∧
      (submitted p).value (data d) (x,r) ≤ v) := by
  have recov := recover μ d hd op
  constructor
  · rintro ⟨hx,h,hv⟩
    have hr := recov.2.2.1 x ⟨hx,h⟩
    exact ⟨worst d x,hr.1.1,h,hr.2.2.le.trans hv⟩
  · rintro ⟨r,hz,h,hv⟩
    have hr := recov.2.2.2 (x,r) ⟨hz,h⟩
    exact ⟨hr.1.1,h,hr.2.2.trans hv⟩

end
end Pricing40
#print axioms Regret39.measurable
#print axioms Regret39.rows
#print axioms Regret39.necessaryAndSufficient
#print axioms Regret39.recover
#print axioms Pricing40.durations
#print axioms Pricing40.twoPrices
#print axioms Pricing40.supporting
#print axioms Pricing40.bounds
#print axioms Pricing40.regret
#print axioms Pricing40.recover
#print axioms Pricing40.thresholds
