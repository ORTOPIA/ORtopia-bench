
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
noncomputable section
namespace Search496
-- P branch only. Interior posterior a after a sale.
-- salesCDF on [a,1), then both CDFs jump or converge to one.
def fs (a z : ℝ) := 1 - a*(1-z)/((1-a)*z)
def fn (a z : ℝ) := 1 - a/z
def stage (z q cdf left : ℝ) :=
  if z ≤ 1 then z*(q+(1-q)*(1-cdf+(cdf-left)/2)) else 0
def payoff (a z : ℝ) : ℝ × ℝ :=
  if z < a then (stage z 0 0 0, stage z a 0 0)
  else if z < 1 then (stage z 0 (fn a z) (fn a z), stage z a (fs a z) (fs a z))
  else (stage z 0 1 (1-a),stage z a 1 1)

theorem inside (a z : ℝ) (ha : 0 < a) (hb : a < 1) (hl : a ≤ z) (hu : z < 1) :
    payoff a z = (a,a) := by
  have hz : z ≠ 0 := ne_of_gt (lt_of_lt_of_le ha hl)
  have hd : 1-a ≠ 0 := ne_of_gt (sub_pos.mpr hb)
  simp only [payoff, if_neg (not_lt.mpr hl), if_pos hu, stage, if_pos hu.le, fn, fs]
  apply Prod.ext <;> dsimp <;> field_simp <;> ring

-- tieOne and all deviations, including z negative or above willingness to pay.
theorem second (a z : ℝ) (ha : 0 < a) (hb : a < 1) :
    (payoff a z).1 ≤ a ∧ (payoff a z).2 ≤ a ∧ payoff a 1 = (a/2,a) := by
  have h1 : payoff a 1 = (a/2,a) := by
    simp [payoff, stage, not_lt.mpr hb.le]
    <;> ring
  by_cases h : z < a
  · have hz := lt_trans h hb
    refine ⟨?_,?_, h1⟩
    · simp [payoff,stage,h,hz.le,h.le]
    · simp [payoff,stage,h,hz.le] <;> nlinarith
  by_cases t : z < 1
  · rw [inside a z ha hb (le_of_not_gt h) t]
    exact ⟨le_rfl, le_rfl, h1⟩
  by_cases e : z = 1
  · rw [e, h1]
    exact ⟨by dsimp; linarith, le_rfl, rfl⟩
  have u : ¬ z ≤ 1 := not_le.mpr (lt_of_le_of_ne (le_of_not_gt t) (Ne.symm e))
  exact ⟨by simp [payoff,h,t,stage,u,ha.le], by simp [payoff,h,t,stage,u,ha.le], h1⟩

-- pool, prior, cut and raise: posterior a/2 below the pooled price, a elsewhere.
-- At a tie the constrained seller earns a on success and a on failure.
-- The unconstrained seller earns 2a on success and a on failure.
def posterior (a p : ℝ) := if p < a then a/2 else a
def first (a p : ℝ) : ℝ × ℝ :=
  if p < a then (p, p + posterior a p) else if p = a then
    ((a+a)/2, (a+a+a)/2) else (a,a)
theorem all_prices (a p : ℝ) (h : 0 < a) (h' : a < 1) :
    0 < posterior a p ∧ posterior a p < 1 ∧
    (first a p).1 ≤ a ∧ (first a p).2 ≤ 3*a/2 ∧
    first a a = (a,3*a/2) ∧
    a*(first a a).1 + (1-a)*(first a a).2 = a*(3-a)/2 := by
  have e : first a a = (a,3*a/2) := by
    simp only [first, lt_irrefl, if_false, if_true]
    apply Prod.ext <;> dsimp <;> ring
  refine ⟨?_,?_,?_,?_,e,?_⟩
  · unfold posterior
    split <;> linarith
  · unfold posterior
    split <;> linarith
  · unfold first
    split
    · dsimp
      linarith
    · split <;> dsimp <;> linarith
  · unfold first
    split
    · rename_i hp
      simp only [posterior, if_pos hp]
      linarith
    · split <;> dsimp <;> linarith
  · rw [e]
    dsimp
    ring

#print axioms inside
#print axioms second
#print axioms all_prices
end Search496

-- Start of r23 mathematical audit
namespace R23Pooling
noncomputable section
open Search496 MeasureTheory Set
open scoped ENNReal

-- Uniform random draws u in [0,1). The nonseller has a genuine atom at one.
def seller (a u : ℝ) := a / (1-(1-a)*u)
def other (a u : ℝ) := min 1 (a/(1-u))
theorem support (a u : ℝ) (ha : 0 < a) (hb : a < 1) (hu : u ∈ Ico (0:ℝ) 1) :
    a ≤ seller a u ∧ seller a u < 1 ∧ a ≤ other a u ∧ other a u ≤ 1 ∧
    (other a u = 1 ↔ 1-a ≤ u) := by
  obtain ⟨h₀,h₁⟩ := hu
  have hd : 0 < 1-u := by linarith
  have hd' : a < 1-(1-a)*u := by nlinarith
  have hz := ha.trans hd'
  unfold seller other
  refine ⟨(le_div_iff hz).mpr ?_, (div_lt_one hz).mpr hd',
    le_min hb.le ((le_div_iff hd).mpr ?_), min_le_left _ _,?_⟩
  · have e : 1-(1-a)*u ≤ 1 := by nlinarith
    nlinarith
  · nlinarith
  · rw [min_eq_left_iff,le_div_iff hd]
    constructor <;> intro h <;> linarith

theorem inverse (a u z : ℝ) (ha : 0 < a) (hb : a < 1) (hu : u ∈ Ico (0:ℝ) 1)
    (hl : a ≤ z) (hh : z < 1) :
    (seller a u ≤ z ↔ u ≤ fs a z) ∧ (other a u ≤ z ↔ u ≤ fn a z) := by
  have hz := ha.trans_le hl
  have hu' := hu.2
  have hd : 0 < 1-(1-a)*u := by nlinarith
  have he := mul_pos (sub_pos.mpr hb) hz
  unfold seller other fs fn
  constructor
  · rw [div_le_iff hd,le_sub_comm,div_le_iff he]
    constructor <;> intro h <;> linarith
  · rw [min_le_iff,or_iff_right (not_le.mpr hh),div_le_iff (sub_pos.mpr hu'),le_sub_comm,div_le_iff hz]
    constructor <;> intro h <;> linarith

theorem atom (a : ℝ) (ha : 0 < a) (hb : a < 1) :
    volume {u | u ∈ Ico (0:ℝ) 1 ∧ other a u = 1} = ENNReal.ofReal a := by
  have eq : {u | u ∈ Ico (0:ℝ) 1 ∧ other a u = 1} = Ico (1-a) 1 := by
    ext u
    constructor
    · rintro ⟨hu,h⟩
      exact ⟨(support a u ha hb hu).2.2.2.2.mp h,hu.2⟩
    · rintro ⟨hl,hr⟩
      have hu : u ∈ Ico (0:ℝ) 1 := ⟨by linarith,hr⟩
      exact ⟨hu,(support a u ha hb hu).2.2.2.2.mpr hl⟩
  rw [eq,Real.volume_Ico]
  congr 1
  ring

theorem attained (a u : ℝ) (ha : 0 < a) (hb : a < 1) (hu : u ∈ Ico (0:ℝ) 1) :
    (payoff a (seller a u)).1 = a ∧ (payoff a (other a u)).2 = a := by
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := support a u ha hb hu
  rw [inside a _ ha hb h₁ h₂]
  refine ⟨rfl,?_⟩
  rcases h₄.eq_or_lt with e|e
  · rw [e,(second a 1 ha hb).2.2]
  · rw [inside a _ ha hb h₃ e]

-- Deviator may replace the entire contingent continuation: x after sale, y after loss.
def dev (a p x y : ℝ) : ℝ × ℝ :=
  let win := (payoff (posterior a p) x).1
  let lose := (payoff a y).2
  if p < a then (p,p+win) else if p=a then ((a+lose)/2,(a+win+lose)/2) else (lose,lose)
theorem strategic (a p x y : ℝ) (ha : 0 < a) (hb : a < 1) :
    (dev a p x y).1 ≤ a ∧ (dev a p x y).2 ≤ 3*a/2 := by
  obtain ⟨hp,hp',_⟩ := all_prices a p ha hb
  have hw := (second _ x hp hp').1
  have hl := (second _ y ha hb).2.1
  by_cases h : p < a
  · simp only [dev,if_pos h,posterior]
    rw [posterior,if_pos h] at hw
    constructor <;> linarith
  rw [posterior,if_neg h] at hw
  simp only [dev,if_neg h,posterior]
  split <;> dsimp <;> constructor <;> linarith

theorem mixed {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (a : ℝ) (ha : 0 < a) (hb : a < 1) (p x y : Ω → ℝ) :
    (∫⁻ w, ENNReal.ofReal (dev a (p w) (x w) (y w)).1 ∂P) ≤ ENNReal.ofReal a ∧
    (∫⁻ w, ENNReal.ofReal (dev a (p w) (x w) (y w)).2 ∂P) ≤ ENNReal.ofReal (3*a/2) := by
  constructor
  · calc
      _ ≤ ∫⁻ _w, ENNReal.ofReal a ∂P := lintegral_mono fun w =>
        ENNReal.ofReal_le_ofReal (strategic a (p w) (x w) (y w) ha hb).1
      _ = _ := by simp
  · calc
      _ ≤ ∫⁻ _w, ENNReal.ofReal (3*a/2) ∂P := lintegral_mono fun w =>
        ENNReal.ofReal_le_ofReal (strategic a (p w) (x w) (y w) ha hb).2
      _ = _ := by simp

theorem noBuyer (z : ℝ) : (if z < 0 then z else (0:ℝ)) ≤ 0 := by
  split <;> linarith
#print axioms support
#print axioms inverse
#print axioms atom
#print axioms attained
#print axioms strategic
#print axioms mixed
#print axioms noBuyer
end
end R23Pooling

-- Start R24
namespace R24Pricing
noncomputable section
open R23Pooling Search496 MeasureTheory Set
open scoped ENNReal
theorem bayes (a : ℝ) (G : Set ℝ) (hG : MeasurableSet G) :
    (∫⁻ p in G, ENNReal.ofReal (posterior a p) ∂Measure.dirac a) =
      ENNReal.ofReal a * Measure.dirac a G ∧
    (∫⁻ p in G, ENNReal.ofReal (1-posterior a p) ∂Measure.dirac a) =
      ENNReal.ofReal (1-a) * Measure.dirac a G := by
  by_cases ha : a ∈ G
  · have eq : (Measure.dirac a).restrict G = Measure.dirac a := by
      ext s hs
      rw [Measure.restrict_apply hs]
      by_cases hx : a ∈ s <;> simp [ha,hx]
    simp [eq,ha,posterior,lintegral_dirac]
  · have eq : (Measure.dirac a).restrict G = 0 := by
      ext s hs
      rw [Measure.restrict_apply hs]
      by_cases hx : a ∈ s <;> simp [ha,hx]
    simp [eq,ha]
theorem measurable_draw :
    Measurable (fun z : ℝ × ℝ => seller z.1 z.2) ∧
    Measurable (fun z : ℝ × ℝ => other z.1 z.2) ∧
    ∀ a, Measurable (posterior a) := by
  refine ⟨measurable_fst.div (measurable_const.sub
    ((measurable_const.sub measurable_fst).mul measurable_snd)),?_,?_⟩
  · exact measurable_const.min (measurable_fst.div (measurable_const.sub measurable_snd))
  · intro a
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const

theorem cdf (a z : ℝ) (ha : 0 < a) (hb : a < 1) (hl : a ≤ z) (hh : z < 1) :
    volume {u | u ∈ Ico (0:ℝ) 1 ∧ seller a u ≤ z} = ENNReal.ofReal (fs a z) ∧
    volume {u | u ∈ Ico (0:ℝ) 1 ∧ other a u ≤ z} = ENNReal.ofReal (fn a z) := by
  have hz := ha.trans_le hl
  have helper (f : ℝ → ℝ) (b : ℝ) (e : ∀ u ∈ Ico (0:ℝ) 1, f u ≤ z ↔ u ≤ b)
      (h : b < 1) :
      volume {u | u ∈ Ico (0:ℝ) 1 ∧ f u ≤ z} = ENNReal.ofReal b := by
    have set : {u | u ∈ Ico (0:ℝ) 1 ∧ f u ≤ z} = Icc 0 b := by
      ext u
      constructor
      · rintro ⟨hu,he⟩
        exact ⟨hu.1,(e u hu).mp he⟩
      · rintro ⟨l,r⟩
        have hu : u ∈ Ico (0:ℝ) 1 := ⟨l,r.trans_lt h⟩
        exact ⟨hu,(e u hu).mpr r⟩
    rw [set,Real.volume_Icc,sub_zero]
  exact ⟨helper (seller a) _ (fun u h => (inverse a u z ha hb h hl hh).1)
      (sub_lt_self _ (div_pos (mul_pos ha (sub_pos.mpr hh)) (mul_pos (sub_pos.mpr hb) hz))),
    helper (other a) _ (fun u h => (inverse a u z ha hb h hl hh).2)
      (sub_lt_self _ (div_pos ha hz))⟩

theorem jointBest (a : ℝ) (ha : 0 < a) (hb : a < 1) (u v : ℝ)
    (hu : u ∈ Ico (0:ℝ) 1) (hv : v ∈ Ico (0:ℝ) 1) :
    IsGreatest {r | ∃ p x y, r = (dev a p x y).1}
      (dev a a (seller a u) (other a v)).1 ∧
    IsGreatest {r | ∃ p x y, r = (dev a p x y).2}
      (dev a a (seller a u) (other a v)).2 := by
  have h := (attained a u ha hb hu).1
  have g := (attained a v ha hb hv).2
  constructor
  · refine ⟨⟨a,seller a u,other a v,rfl⟩,?_⟩
    rintro _ ⟨p,x,y,rfl⟩
    apply (strategic a p x y ha hb).1.trans
    simp [dev,g]
  · refine ⟨⟨a,seller a u,other a v,rfl⟩,?_⟩
    rintro _ ⟨p,x,y,rfl⟩
    apply (strategic a p x y ha hb).2.trans
    simp [dev,posterior,g,h]; linarith
#print axioms bayes
#print axioms measurable_draw
#print axioms cdf
#print axioms jointBest
end
end R24Pricing

namespace Pool24
open Search496 R23Pooling R24Pricing MeasureTheory Set
open scoped ENNReal
noncomputable section
abbrev Prices := Bool → ℝ
abbrev Winner := Option Bool

-- A common draw rule with private random seed u for each firm. Nothing in the
-- rule refers to a rival's simultaneous draw or to the firm's original type.
def price (a : ℝ) (x : Prices) (w : Winner) (i : Bool) (u : ℝ) :=
  match w with
  | none => 0
  | some s => if s = i then seller (posterior a (x s)) u else other (posterior a (x s)) u
def continuation (a : ℝ) (x : Prices) (w : Winner) :=
  match w with
  | none => 0
  | some s => posterior a (x s)
def earning (a : ℝ) (x : Prices) (w : Winner) (i : Bool) (p : ℝ) :=
  match w with
  | none => if p < 0 then p else 0
  | some s => if s = i then (payoff (posterior a (x s)) p).1 else
                (payoff (posterior a (x s)) p).2

theorem rule (a : ℝ) (w : Winner) (i : Bool) :
    Measurable (fun z : Prices × ℝ => price a z.1 w i z.2) := by
  cases w with
  | none => exact measurable_const
  | some s =>
    have ms : Measurable (fun z : Prices × ℝ => (posterior a (z.1 s),z.2)) :=
      ((measurable_draw.2.2 a).comp ((measurable_pi_apply s).comp measurable_fst)).prod_mk
        measurable_snd
    by_cases e : s = i
    · simp only [price,if_pos e]
      exact measurable_draw.1.comp ms
    · simp only [price,if_neg e]
      exact measurable_draw.2.1.comp ms

theorem exchange (a : ℝ) (x : Prices) (w : Winner) (i : Bool) (u : ℝ) :
    price a (fun j => x (!j)) (w.map (!·)) (!i) u = price a x w i u := by
  cases w with
  | none => rfl
  | some b => cases b <;> cases i <;> rfl

theorem atomic (a p : ℝ) (h : 0 < Measure.dirac a {p}) :
    posterior a p = a*1 / (a*1 + (1-a)*1) := by
  by_cases e : a = p
  · subst p
    rw [posterior,if_neg (lt_irrefl a)]
    rw [show a*1+(1-a)*1=1 by ring];ring
  · simp [e] at h

theorem bestAt (a : ℝ) (ha : 0 < a) (hb : a < 1) (x : Prices) (w : Winner) (i : Bool)
    (u : ℝ) (hu : u ∈ Ico (0:ℝ) 1) :
    earning a x w i (price a x w i u) = continuation a x w ∧
    ∀ p, earning a x w i p ≤ continuation a x w := by
  cases w with
  | none => exact ⟨by simp [earning,price,continuation],noBuyer⟩
  | some b =>
    obtain ⟨l,h,_⟩ := all_prices a (x b) ha hb
    by_cases e : b = i
    · simp only [price,earning,if_pos e,continuation]
      exact ⟨(attained _ u l h hu).1,fun p => (second _ p l h).1⟩
    · simp only [price,earning,if_neg e,continuation]
      exact ⟨(attained _ u l h hu).2,fun p => (second _ p l h).2.1⟩

theorem mixedSecond {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (a : ℝ) (ha : 0 < a) (hb : a < 1) (x : Prices) (w : Winner) (i : Bool)
    (D U : Ω → ℝ) (hu : ∀ᵐ t ∂P, U t ∈ Ico (0:ℝ) 1) :
    (∫⁻ t, ENNReal.ofReal (earning a x w i (D t)) ∂P) ≤
    (∫⁻ t, ENNReal.ofReal (earning a x w i (price a x w i (U t))) ∂P) := by
  apply lintegral_mono_ae
  filter_upwards [hu] with t ht
  apply ENNReal.ofReal_le_ofReal
  have h := bestAt a ha hb x w i _ ht
  rw [h.1]
  exact h.2 _

-- Include the zero benchmark and every realised deviation. Random mixtures
-- satisfy the same bound by mixed and mixedSecond, even for negative offers.
def deviations (a : ℝ) : Set ℝ :=
  {g | g = 0 ∨
    (∃ p x y, g = (dev a p x y).1 - a ∨ g = (dev a p x y).2 - 3*a/2) ∨
    ∃ x w i z, g = earning a x w i z - continuation a x w}
theorem exactRegret (a : ℝ) (ha : 0 < a) (hb : a < 1) : IsGreatest (deviations a) 0 := by
  refine ⟨Or.inl rfl,?_⟩
  intro g hg
  rcases hg with rfl|⟨p,x,y,rfl|rfl⟩|⟨x,w,i,z,rfl⟩
  · exact le_rfl
  · exact sub_nonpos.mpr (strategic a p x y ha hb).1
  · exact sub_nonpos.mpr (strategic a p x y ha hb).2
  · exact sub_nonpos.mpr ((bestAt a ha hb x w i 0 ⟨le_rfl,zero_lt_one⟩).2 z)

theorem ten (a : Fin 10 → ℝ) (valid : ∀ k, 0 < a k ∧ a k < 1) :
    IsGreatest (⋃ k, deviations (a k)) 0 ∧
    sSup (⋃ k, deviations (a k)) = 0 := by
  have h : IsGreatest (⋃ k, deviations (a k)) 0 := by
    refine ⟨mem_iUnion.mpr ⟨0,Or.inl rfl⟩,?_⟩
    intro x hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    exact (exactRegret _ (valid k).1 (valid k).2).2 hk
  exact ⟨h,h.csSup_eq⟩
#print axioms rule
#print axioms exchange
#print axioms atomic
#print axioms bestAt
#print axioms mixedSecond
#print axioms exactRegret
#print axioms ten
end
end Pool24

namespace Pool24
open Search496 R23Pooling R24Pricing MeasureTheory Set
noncomputable section
-- Distinct types can be separated by the initial quote only if a measurable
-- set has full probability under one distribution and zero under the other.
def separated (μ ν : Measure ℝ) :=
  ∃ E, MeasurableSet E ∧ μ E = 0 ∧ ν Eᶜ = 0
theorem neverSeparated (a : ℝ) :
    ¬separated (Measure.dirac a) (Measure.dirac a) := by
  rintro ⟨E,hm,h1,h2⟩
  by_cases h : a ∈ E
  · simp [Measure.dirac_apply' _ hm,h] at h1
  · simp [Measure.dirac_apply' _ hm.compl,h] at h2
def cap (a c u : ℝ) :=
  c ≤ 1 ∧ u ≤ 2 ∧ a*c + (1-a)*u ≤ 2-a
theorem realizedCaps (a : ℝ) (ha : 0 < a) (hb : a < 1) :
    cap a a (3*a/2) ∧ (∀ p, posterior a p ≠ 0 ∧ posterior a p ≠ 1) ∧
    IsGreatest (deviations a) 0 := by
  refine ⟨⟨hb.le,by linarith,?_⟩,?_,exactRegret _ ha hb⟩
  · have h1 := mul_le_mul_of_nonneg_left hb.le ha.le
    have h2 := mul_le_mul_of_nonneg_left (show 3*a/2 ≤ 2 by linarith)
      (sub_nonneg.mpr hb.le)
    linarith
  · intro p
    obtain ⟨l,u,_⟩ := all_prices a p ha hb
    exact ⟨l.ne',u.ne⟩
#print axioms neverSeparated
#print axioms realizedCaps
end
end Pool24


namespace Ref26
noncomputable section
open Search496 R23Pooling Pool24 MeasureTheory Set
open scoped ENNReal
-- At every strictly undercutting sale, public posterior zero: the seller
-- is believed to have stock; both firms quote zero in the continuation.
def belief (a p : ℝ) : ℝ := if p < a then 0 else a
def low (a : ℝ) (x : Prices) (w : Winner) := match w with
  | none => False
  | some i => x i < a
instance decLow (a : ℝ) (x : Prices) (w : Winner) : Decidable (low a x w) :=
  Classical.propDecidable _
def quote (a : ℝ) (x : Prices) (w : Winner) (i : Bool) (u : ℝ) :=
  if low a x w then 0 else price a x w i u
def pay (a : ℝ) (x : Prices) (w : Winner) (i : Bool) (p : ℝ) :=
  if low a x w then (if p < 0 then p else 0) else earning a x w i p
theorem measurable (a : ℝ) (w : Winner) (i : Bool) :
    Measurable (fun z : Prices × ℝ => quote a z.1 w i z.2) ∧ Measurable (belief a) := by
  constructor
  · apply Measurable.ite _ measurable_const (rule a w i)
    cases w with
    | none => simp [low]
    | some j =>
      have hm : Measurable (fun z : Prices × ℝ => z.1 j) := by
        simpa only [Function.comp_def] using
          ((measurable_pi_apply j : Measurable (fun f : Prices => f j)).comp
            (measurable_fst : Measurable (fun z : Prices × ℝ => z.1)))
      change MeasurableSet {z : Prices × ℝ | z.1 j < a}
      exact measurableSet_lt hm measurable_const
  · exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const
theorem symmetric (a : ℝ) (x : Prices) (w : Winner) (i : Bool) (u : ℝ) :
    quote a (fun j => x (!j)) (w.map (!·)) (!i) u = quote a x w i u := by
  have he : low a (fun j => x (!j)) (w.map (!·)) ↔ low a x w := by
    cases w with
    | none => exact Iff.rfl
    | some j => cases j <;> exact Iff.rfl
  simp only [quote,he,exchange]
theorem continuationBest (a : ℝ) (ha : 0 < a) (hb : a < 1)
    (x : Prices) (w : Winner) (i : Bool) (u : ℝ) (hu : u ∈ Ico (0:ℝ) 1) :
    ∀ p, pay a x w i p ≤ pay a x w i (quote a x w i u) := by
  intro p
  by_cases h : low a x w
  · simp only [pay,quote,if_pos h,lt_self_iff_false,if_false]
    exact noBuyer p
  simp only [pay,quote,if_neg h]
  obtain ⟨he,hm⟩ := bestAt a ha hb x w i u hu
  rw [he]; exact hm p
def income (a p x y : ℝ) : ℝ × ℝ :=
  if p < a then (p,p+(if x < 0 then x else 0)) else dev a p x y
theorem best (a p x y : ℝ) (ha : 0 < a) (hb : a < 1) :
    (income a p x y).1 ≤ a ∧ (income a p x y).2 ≤ 3*a/2 := by
  unfold income
  split
  · exact ⟨by dsimp;linarith,by dsimp;linarith [noBuyer x]⟩
  exact strategic a p x y ha hb
theorem path (a u v : ℝ) (ha : 0 < a) (hb : a < 1) (hu : u ∈ Ico (0:ℝ) 1)
    (hv : v ∈ Ico (0:ℝ) 1) :
    income a a (seller a u) (other a v) = (a,3*a/2) := by
  simp only [income,lt_self_iff_false,if_false,dev,posterior,ite_true,
    (attained a u ha hb hu).1,(attained a v ha hb hv).2]
  apply Prod.ext <;> dsimp <;> ring
theorem separates (a : ℝ) (ha : 0 < a) (hb : a < 1) :
    belief a a = a ∧ (∀ p, p < a → 0 ≤ belief a p ∧ belief a p ≤ a/2) ∧
    (∀ p x y, (income a p x y).1 ≤ a ∧ (income a p x y).2 ≤ 3*a/2) ∧
    (∀ x w i u, u ∈ Ico (0:ℝ) 1 → ∀ p, pay a x w i p ≤ pay a x w i (quote a x w i u)) ∧
    (∃ p, 0 < p ∧ p < a ∧ p ≤ 1 ∧ ¬ 0 < belief a p) := by
  refine ⟨by simp [belief],?_,fun p x y => best a p x y ha hb,
    continuationBest a ha hb, a/2, by linarith,by linarith,by linarith,?_⟩
  · intro p hp; simp [belief,hp];linarith
  simp [belief,show a/2 < a by linarith]
theorem bayes (a : ℝ) (G : Set ℝ) (hG : MeasurableSet G) :
    (∫⁻ p in G, ENNReal.ofReal (belief a p) ∂Measure.dirac a) =
      ENNReal.ofReal a * Measure.dirac a G ∧
    (∫⁻ p in G, ENNReal.ofReal (1-belief a p) ∂Measure.dirac a) =
      ENNReal.ofReal (1-a) * Measure.dirac a G := by
  by_cases ha : a ∈ G
  · have eq : (Measure.dirac a).restrict G = Measure.dirac a := by
      ext s hs
      rw [Measure.restrict_apply hs]
      by_cases hx : a ∈ s <;> simp [ha,hx]
    simp [eq,ha,belief,lintegral_dirac]
  · have eq : (Measure.dirac a).restrict G = 0 := by
      ext s hs
      rw [Measure.restrict_apply hs]
      by_cases hx : a ∈ s <;> simp [ha,hx]
    simp [eq,ha]

theorem mixed {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (a : ℝ) (ha : 0 < a) (hb : a < 1) (p x y : Ω → ℝ) :
    (∫⁻ w, ENNReal.ofReal (income a (p w) (x w) (y w)).1 ∂P) ≤ ENNReal.ofReal a ∧
    (∫⁻ w, ENNReal.ofReal (income a (p w) (x w) (y w)).2 ∂P) ≤ ENNReal.ofReal (3*a/2) := by
  constructor
  · calc
      _ ≤ ∫⁻ _w, ENNReal.ofReal a ∂P := lintegral_mono fun w =>
        ENNReal.ofReal_le_ofReal (best a (p w) (x w) (y w) ha hb).1
      _ = _ := by simp
  · calc
      _ ≤ ∫⁻ _w, ENNReal.ofReal (3*a/2) ∂P := lintegral_mono fun w =>
        ENNReal.ofReal_le_ofReal (best a (p w) (x w) (y w) ha hb).2
      _ = _ := by simp



#print axioms measurable
#print axioms symmetric
#print axioms continuationBest
#print axioms best
#print axioms path
#print axioms separates
#print axioms bayes
#print axioms mixed
end
end Ref26
