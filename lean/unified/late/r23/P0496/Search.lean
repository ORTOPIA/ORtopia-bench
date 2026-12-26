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
