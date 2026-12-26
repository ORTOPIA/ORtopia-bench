import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.IntervalIntegral
noncomputable section
namespace Search485
-- One class, N=1, service rate 3/2, range [0,2], maximum price 1.
-- x=z-1. e=0 is market in the manuscript. e=1/100 is another smooth inverse demand.
def quote (e x : ℝ) := (1-x)/2 - e*(1-x^2)*x^2
def revenue (e x : ℝ) := (1+x)*quote e x
def polynomial (e x : ℝ) := 1/2 - (1/2+e)*x^2 - e*x^3 + e*x^4 + e*x^5
def slope (e x : ℝ) := -(1+2*e)*x - 3*e*x^2 + 4*e*x^3 + 5*e*x^4
def second (e x : ℝ) := -(1+2*e) - 6*e*x + 12*e*x^2 + 20*e*x^3

theorem derivatives (e x : ℝ) : HasDerivAt (revenue e) (slope e x) x ∧
    HasDerivAt (slope e) (second e x) x := by
  have h := hasDerivAt_id' x
  have h2 := h.pow 2
  have h3 := h.pow 3
  have h4 := h.pow 4
  have h5 := h.pow 5
  have eq : revenue e = polynomial e := by
    funext y
    unfold revenue quote polynomial
    ring
  rw [eq]
  constructor
  · have hx := (((((hasDerivAt_const x (1/2:ℝ)).sub
      (h2.const_mul (1/2+e))).sub (h3.const_mul e)).add (h4.const_mul e)).add (h5.const_mul e))
    convert hx using 1
    <;> simp [polynomial,slope] <;> ring
  · have hx := ((((h.const_mul (-(1+2*e))).sub
      (h2.const_mul (3*e))).add (h3.const_mul (4*e))).add (h4.const_mul (5*e)))
    convert hx using 1
    <;> simp [slope,second] <;> ring

theorem regularity (x : ℝ) (hl : -1 ≤ x) (hu : x ≤ 1) :
    quote (1/100) (-1) = 1 ∧ quote (1/100) 1 = 0 ∧
    second (1/100) x < 0 ∧
    (x ≠ 0 → revenue (1/100) x < revenue (1/100) 0) := by
  have h : x^2 ≤ 1 := by nlinarith
  have h3 : x^3 ≤ 1 := by nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hu)]
  refine ⟨by norm_num [quote],by norm_num [quote],?_,?_⟩
  · unfold second
    linarith
  · intro hx
    have h₀ := mul_nonneg (mul_nonneg (show 0 ≤ 1+x by linarith) (sub_nonneg.mpr h)) (sq_nonneg x)
    unfold revenue quote
    nlinarith [sq_pos_of_ne_zero hx]

theorem decreasing (x y : ℝ) (hl : -1 ≤ x) (hu : y ≤ 1) (hxy : x < y) :
    quote (1/100) y < quote (1/100) x := by
  have sx : x^2 ≤ 1 := by nlinarith
  have sy : y^2 ≤ 1 := by nlinarith
  have h : (y+x)*(x^2+y^2-1) ≤ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ 2-y-x by linarith) (show 0 ≤ x^2+y^2 by nlinarith),
      mul_nonneg (show 0 ≤ 2+y+x by linarith) (show 0 ≤ 2-x^2-y^2 by linarith)]
  unfold quote
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy.le) (sub_nonneg.mpr h)]

-- matrix, work, policy and cost. With K'=0 and c=0 all admissible paths
-- have exactly this bill; the driver, reflection and filtration drop out of the bill.
def A (e : ℝ) := -second e 0/2
def loss (e : ℝ) := ((2/3:ℝ)^2 / A e)⁻¹
def shift := (2/3:ℝ)*(1-3/2)
def bill (e t : ℝ) (u : ℝ → ℝ) :=
  ((∫ s in (0:ℝ)..t, loss e * (u s + shift)^2) + 0) / t
theorem separation (t : ℝ) (ht : 0 < t) (u : ℝ → ℝ) (h : ∀ s, -0 ≤ u s ∧ u s ≤ 0) :
    bill 0 t u = 1/8 ∧ bill (1/100) t u = 51/400 := by
  have f : u = fun _ => 0 := by
    funext s
    linarith [(h s).1,(h s).2]
  rw [f]
  have h₀ := ht.ne'
  constructor <;> norm_num [bill,loss,A,second,shift,intervalIntegral.integral_const,
    smul_eq_mul] <;> field_simp <;> ring

#print axioms derivatives
#print axioms regularity
#print axioms decreasing
#print axioms separation
open Filter MeasureTheory Set
open scoped ENNReal
-- Broaden the manuscript's p(z)=P*(1-z/T) to *any* affine inverse demand.
def priceLine (a b z : ℝ) := a - b*z
def grossLine (a b z : ℝ) := z * priceLine a b z
def agrees (a b : ℝ) := priceLine a b 0 = 1 ∧
    (priceLine a b 2 = 0 ∨ ∀ z ∈ Icc (0:ℝ) 2, grossLine a b z ≤ grossLine a b 1)

theorem pinned (a b : ℝ) (h : agrees a b) : a = 1 ∧ b = 1/2 := by
  obtain ⟨h0,h1⟩ := h
  have ha : a = 1 := by simpa [priceLine] using h0
  subst a
  refine ⟨rfl,?_⟩
  rcases h1 with h | h
  · unfold priceLine at h
    linarith
  · have ht := h 2 ⟨by norm_num,le_rfl⟩
    unfold grossLine priceLine at ht
    have hb : 1/3 ≤ b := by linarith
    have hb' : 0 < b := by linarith
    have hv : 1/(2*b) ∈ Icc (0:ℝ) 2 := by
      exact ⟨by positivity,(div_le_iff (by positivity : 0 < 2*b)).mpr (by linarith)⟩
    have hmax := h _ hv
    have heq : grossLine 1 b (1/(2*b)) = 1/(4*b) := by
      unfold grossLine priceLine
      field_simp
      <;> ring
    rw [heq] at hmax
    unfold grossLine priceLine at hmax
    have hbound := (div_le_iff (by positivity : 0 < 4*b)).mp hmax
    nlinarith [sq_nonneg (2*b-1)]

theorem manuscript_calibration (P T : ℝ)
    (choke : P*(1-0/T) = 1)
    (data : P*(1-2/T) = 0 ∨ ∀ z ∈ Icc (0:ℝ) 2, z*(P*(1-z/T)) ≤ 1*(P*(1-1/T))) :
    P = 1 ∧ P/T = 1/2 := by
  have he (z : ℝ) : priceLine P (P/T) z = P*(1-z/T) := by
    unfold priceLine
    ring
  apply pinned
  refine ⟨by rw [he]; exact choke, ?_⟩
  rcases data with h | h
  · exact Or.inl ((he 2).trans h)
  · right
    intro z hz
    unfold grossLine
    rw [he,he]
    exact h z hz

theorem line_curvature (a b z : ℝ) :
    HasDerivAt (grossLine a b) (a-2*b*z) z ∧
    HasDerivAt (fun v : ℝ => a-2*b*v) (-2*b) z := by
  have h := hasDerivAt_id' z
  constructor
  · have h₁ := h.mul ((hasDerivAt_const z a).sub (h.const_mul b))
    convert h₁ using 1 <;> simp [grossLine,priceLine] <;> ring
  · have h₂ := (hasDerivAt_const z a).sub (h.const_mul (2*b))
    convert h₂ using 1 <;> simp <;> ring

theorem inverse_regular (x : ℝ) (hl : -1 ≤ x) (hu : x ≤ 1) :
    ∃ v : ℝ, HasDerivAt (quote (1/100)) v x ∧ v ≤ -11/25 := by
  have h := hasDerivAt_id' x
  have hx := (((hasDerivAt_const x (1:ℝ)).sub h).div_const 2).sub
    ((((hasDerivAt_const x (1:ℝ)).sub (h.pow 2)).const_mul (1/100:ℝ)).mul (h.pow 2))
  have hh : x^2 ≤ 1 := by nlinarith
  have h3 : x^3 ≤ 1 := by nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hu)]
  refine ⟨-1/2 + (4*x^3-2*x)/100,?_,by linarith⟩
  convert hx using 1 <;> simp [quote] <;> ring

-- Use a positive action radius. For every trajectory, not merely at the
-- minimizer, the running prices of the two problems occupy disjoint intervals.
def admissibleAction (u : ℝ) := -(1/1000) ≤ u ∧ u ≤ 1/1000
def unitCost (curv u : ℝ) := ((2/3:ℝ)^2/curv)⁻¹ * (u+shift)^2
theorem prices (a b u v : ℝ) (h : agrees a b)
    (hu : admissibleAction u) (hv : admissibleAction v) :
    unitCost b u ≤ 63/500 ∧ (63:ℝ)/500 < 253/2000 ∧ 253/2000 ≤ unitCost (A (1/100)) v := by
  rw [(pinned a b h).2]
  obtain ⟨h₁,h₂⟩ := hu
  obtain ⟨h₃,h₄⟩ := hv
  have left := mul_nonneg (show 0 ≤ u + 1/1000 by linarith)
    (show 0 ≤ 2/3+1/1000-u by linarith)
  have right := mul_nonneg (show 0 ≤ 1/1000-v by linarith)
    (show 0 ≤ 2/3-1/1000-v by linarith)
  norm_num [unitCost,A,second,shift]
  constructor <;> linarith

variable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
def average (cost : Ω → ℝ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  (∫⁻ w, ∫⁻ s in Icc 0 t, ENNReal.ofReal (cost w s) ∂volume ∂P) / ENNReal.ofReal t
def objective (cost : Ω → ℝ → ℝ) := limsup (average P cost) atTop

theorem ordered {f g : Ω → ℝ → ℝ} (h : ∀ w s, f w s ≤ g w s) :
    objective P f ≤ objective P g := by
  unfold objective
  refine limsup_le_limsup ?_
  filter_upwards with t
  unfold average
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact mul_le_mul_right' (lintegral_mono fun w => lintegral_mono fun s =>
    ENNReal.ofReal_le_ofReal (h w s)) _

theorem constant_value (r : ℝ) (hr : 0 ≤ r) :
    objective P (fun _ _ => r) = ENNReal.ofReal r := by
  have ev : average P (fun _ _ => r) =ᶠ[atTop] fun _ => ENNReal.ofReal r := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    simp only [average,lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc,
      sub_zero,measure_univ,mul_one]
    rw [← ENNReal.ofReal_mul hr,← ENNReal.ofReal_div_of_pos ht,mul_div_cancel_right₀ _ ht.ne']
  unfold objective
  rw [limsup_congr ev]
  simp

-- The compared controls, reflected paths and even probability spaces can differ.
theorem no_repricing {Ω' : Type} [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (a b : ℝ) (h : agrees a b) (u : Ω → ℝ → ℝ) (v : Ω' → ℝ → ℝ)
    (hu : ∀ w s, admissibleAction (u w s)) (hv : ∀ w s, admissibleAction (v w s)) :
    objective P (fun w s => unitCost b (u w s)) ≤ ENNReal.ofReal (63/500) ∧
    ENNReal.ofReal (63/500) < ENNReal.ofReal (253/2000) ∧
    ENNReal.ofReal (253/2000) ≤ objective Q (fun w s => unitCost (A (1/100)) (v w s)) := by
  have h₀ : admissibleAction 0 := by norm_num [admissibleAction]
  refine ⟨?_,(ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num),?_⟩
  · rw [← constant_value P (63/500) (by norm_num)]
    exact ordered P (fun w s => (prices a b _ 0 h (hu w s) h₀).1)
  · rw [← constant_value Q (253/2000) (by norm_num)]
    exact ordered Q (fun w s => (prices a b 0 _ h h₀ (hv w s)).2.2)

#print axioms manuscript_calibration
#print axioms pinned
#print axioms line_curvature
#print axioms inverse_regular
#print axioms prices
#print axioms ordered
#print axioms constant_value
#print axioms no_repricing
end Search485
