import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.Probability.Distributions.Gaussian
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring
open scoped BigOperators
noncomputable section
namespace Search465

-- Reference A1-A3 and B1-B2. Scalar feature, unknown theta in {4,10},
-- noise uniform on [-1,1], h = k = c = 1, horizon 108.
def feature (p : ℝ) := 3-p^2
def curve (θ p : ℝ) := θ - 6 + 2 * feature p
def affine (u b p : ℝ) := u + b * (1 - p) -- demand_law
def estimate (p d : ℝ) : ℝ := if d + 2*p^2 < 7 then 4 else 10
def price (p : ℝ) := 0 ≤ p ∧ p ≤ 1

lemma controls (p q : ℝ) (hp : price p) (hq : price q) (hle : q ≤ p) :
    |feature p| ≤ 3 ∧ |feature p - feature q| ≤ 3 * |p-q| ∧
    |curve 4 p - curve 4 q| ≤ 3^2 * |p-q| ∧ curve 4 p ≤ curve 4 q := by
  obtain ⟨hp₀,hp₁⟩ := hp
  obtain ⟨hq₀,hq₁⟩ := hq
  have h : 0 ≤ p^2-q^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hle) (add_nonneg hp₀ hq₀)]
  have t : p^2-q^2 ≤ 2*(p-q) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ 2-(p+q) by linarith)]
  have ss : p^2 ≤ 1 := by nlinarith
  unfold curve feature
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  refine ⟨abs_le.mpr ⟨by linarith, by nlinarith [sq_nonneg p]⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩, by linarith⟩

theorem oracle (θ p z : ℝ) (ht : θ = 4 ∨ θ = 10) (hp : price p) (hz : |z| ≤ 1) :
    1 ≤ curve θ p + z ∧ curve θ p + z ≤ 11 ∧ estimate p (curve θ p + z) = θ := by
  obtain ⟨hz₀,hz₁⟩ := abs_le.mp hz
  obtain ⟨hp₀,hp₁⟩ := hp
  have ss : p^2 ≤ 1 := by nlinarith
  unfold estimate curve feature
  rcases ht with rfl | rfl
  · exact ⟨by linarith, by nlinarith [sq_nonneg p], if_pos (by linarith)⟩
  · exact ⟨by linarith, by nlinarith [sq_nonneg p], if_neg (by linarith)⟩

-- stock_flow, profit_account. q=y-x. Holding cost is a constant, so current
-- conditional profit does not depend on the inventory and q=0 is always feasible.
def gross (D : ℝ → ℝ) (p q z : ℝ) := p*(D p + z) - q - (if q > 0 then 1 else 0) - 1
def gain (D : ℝ → ℝ) (p q : ℝ) := gross D p q 0
theorem pair (D : ℝ → ℝ) (p q z : ℝ) :
    (gross D p q z + gross D p q (-z))/2 = gain D p q := by
  unfold gain gross
  ring

theorem incompatible : ¬ ∃ u b, ∀ p, price p → affine u b p = curve 4 p := by
  rintro ⟨u,b,h⟩
  have a := h 0 (by norm_num [price])
  have c := h 1 (by norm_num [price])
  have d := h (4/5) (by norm_num [price])
  unfold affine curve feature at a c d
  linarith

theorem separation (u b : ℝ) (h₀ : affine u b 0 = curve 4 0) (h₁ : affine u b 1 = curve 4 1)
    (p q : Fin 108 → ℝ) (hq : ∀ i, 0 ≤ q i) :
    (∑ i, gain (affine u b) (p i) (q i))/108 ≤ 1 ∧
    gain (affine u b) 1 0 = 1 ∧ gain (curve 4) (4/5) 0 = 147/125 := by
  unfold affine curve feature at h₀ h₁
  have hu : u = 2 := by linarith
  have hb : b = 2 := by linarith
  subst u
  subst b
  have h : ∀ i, gain (affine 2 2) (p i) (q i) ≤ 1 := by
    intro i
    simp only [gain, gross, affine]
    split <;> nlinarith [sq_nonneg (p i - 1), hq i]
  have s : (∑ i, gain (affine 2 2) (p i) (q i)) ≤ ∑ _i : Fin 108, (1:ℝ) :=
    Finset.sum_le_sum fun i _ => h i
  simp at s
  exact ⟨by linarith, by norm_num [gain,gross,affine],
    by norm_num [gain,gross,curve,feature]⟩
open MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω]
-- Constant quote p, order-up-to level = carried inventory, quantity zero.
-- The fixed fee does not fire and h(v)=1 even when inventory is negative.
def avg (P : Measure Ω) (D : ℝ → ℝ) (z : Fin 108 → Ω → ℝ) (p : ℝ) :=
  (∫ w, ∑ i, gross D p 0 (z i w) ∂P) / 108
theorem quoteValue (P : Measure Ω) [IsProbabilityMeasure P]
    (D : ℝ → ℝ) (z : Fin 108 → Ω → ℝ) (p : ℝ)
    (hz : ∀ i, Integrable (z i) P) (mean : ∀ i, (∫ w, z i w ∂P) = 0) :
    avg P D z p = p * D p - 1 := by
  have expand (i : Fin 108) (w : Ω) :
      gross D p 0 (z i w) = (p * D p - 1) + p * z i w := by
    simp [gross]; ring
  unfold avg
  simp_rw [expand]
  have integ (i : Fin 108) : Integrable (fun w => p * D p - 1 + p * z i w) P :=
    (integrable_const _).add ((hz i).const_mul _)
  rw [integral_finset_sum _ (fun i _ => integ i)]
  have step (i : Fin 108) :
      (∫ w, p * D p - 1 + p * z i w ∂P) = p * D p - 1 := by
    rw [integral_add (integrable_const _) ((hz i).const_mul _),show (∫ w, p * z i w ∂P) = p * (∫ w, z i w ∂P) from integral_smul p (z i),mean]
    simp
  simp_rw [step]
  simp
  <;> ring
def ranking (v : ℝ → ℝ) := v 1 < v (31/50) ∧ v (4/5) < v (41/50)
theorem opposing (u b : ℝ) :
    price 1 ∧ price (31/50) ∧ price (4/5) ∧ price (41/50) ∧
    ranking (fun p => p * curve 4 p - 1) ∧
    ¬ranking (fun p => p * affine u b p - 1) := by
  refine ⟨by norm_num [price],by norm_num [price],by norm_num [price],by norm_num [price],
    by norm_num [ranking,curve,feature],?_⟩
  rintro ⟨h,g⟩
  simp only [affine] at h g
  linarith
theorem noOrdering {Ω' : Type} [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (z : Fin 108 → Ω → ℝ) (e : Fin 108 → Ω' → ℝ)
    (hz : ∀ i, Integrable (z i) P) (mean : ∀ i, (∫ w, z i w ∂P) = 0)
    (he : ∀ i, Integrable (e i) Q) (me : ∀ i, (∫ w, e i w ∂Q) = 0) :
    ranking (avg P (curve 4) z) ∧ ¬∃ u b, ranking (avg Q (affine u b) e) := by
  refine ⟨?_,?_⟩
  · have eq : avg P (curve 4) z = (fun p => p * curve 4 p - 1) := funext (fun p => quoteValue P (curve 4) z p hz mean)
    rw [eq]
    exact (opposing 0 0).2.2.2.2.1
  · rintro ⟨u,b,h⟩
    have eq : avg Q (affine u b) e = (fun p => p * affine u b p - 1) := funext (fun p => quoteValue Q (affine u b) e p he me)
    rw [eq] at h
    exact (opposing u b).2.2.2.2.2 h
#print axioms quoteValue
#print axioms opposing
#print axioms noOrdering
#print axioms controls
#print axioms oracle
#print axioms pair
#print axioms incompatible
#print axioms separation
end Search465
