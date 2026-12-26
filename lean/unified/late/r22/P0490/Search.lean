import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Lebesgue
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Search490

-- parameters, demandLaw, root. T = 2, L = 1, h = c = 1.
def demand (b : Bool) : ℝ := if b then 2 else 1
def mass (a b z : ℝ) : ℝ := ((if z = a then 1 else 0) + (if z = b then 1 else 0)) / 2
def root (i x : ℝ) : Prop :=
  0 ≤ i ∧ 0 ≤ x ∧ ((∃ b : ℝ, 0 < b ∧ ∀ z, mass 1 2 z = mass 0 b z) → i = 0 ∧ x = 0)
theorem allowed : root 10 0 ∧ root 0 0 ∧
    (∀ z, mass 1 2 z < 1) ∧ ((1:ℝ)^3 + 2^3)/2 = 9/2 := by
  have hn : ¬ ∃ b : ℝ, 0 < b ∧ ∀ z, mass 1 2 z = mass 0 b z := by
    rintro ⟨b, hb, h⟩
    have h0 := h 0
    norm_num [mass, ne_of_lt hb] at h0
  refine ⟨⟨by norm_num, le_rfl, fun h => False.elim (hn h)⟩,
    ⟨le_rfl, le_rfl, fun _ => ⟨rfl, rfl⟩⟩, ?_, by norm_num⟩
  intro z
  by_cases e : z = 1
  · norm_num [mass, e]
  by_cases f : z = 2 <;> norm_num [mass, e, f]

-- receive, order, cutoff, shift, balance, charge, total.
-- These are the realized orders, so a bound universal in a and b covers all feedback policies.
def stock (i a d : ℝ) := max (i + a - d) 0
def charge (i a d : ℝ) := stock i a d + max (-(i + a - d)) 0
def bill (i a b d e f : ℝ) :=
  let j := stock i 0 d
  charge j a e + charge (stock j a e) b f

lemma bounds (b : Bool) : 1 ≤ demand b ∧ demand b ≤ 2 := by
  cases b <;> norm_num [demand]

theorem separate (d e f : Bool) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    bill 0 0 0 (demand d) (demand e) (demand f) ≤ 4 ∧
    10 ≤ bill 10 a b (demand d) (demand e) (demand f) ∧
    bill 0 1 0 (demand d) (demand e) (demand f) <
      bill 0 0 0 (demand d) (demand e) (demand f) ∧
    bill 10 a b (demand d) (demand e) (demand f) =
      bill 10 0 0 (demand d) (demand e) (demand f) + 2*a + b := by
  obtain ⟨hd,hd'⟩ := bounds d
  obtain ⟨he,he'⟩ := bounds e
  obtain ⟨hf,hf'⟩ := bounds f
  have h₀ : bill 0 0 0 (demand d) (demand e) (demand f) = demand e + demand f := by
    simp [bill, charge, stock, max_eq_right (show -demand d ≤ 0 by linarith),
      max_eq_right (show -demand e ≤ 0 by linarith), max_eq_right (show -demand f ≤ 0 by linarith),
      max_eq_left (show 0 ≤ demand e by linarith), max_eq_left (show 0 ≤ demand f by linarith)]
  have h₁ : bill 0 1 0 (demand d) (demand e) (demand f) = demand e - 1 + demand f := by
    simp [bill, charge, stock, max_eq_right (show -demand d ≤ 0 by linarith),
      max_eq_right (show 1 - demand e ≤ 0 by linarith), max_eq_right (show -demand f ≤ 0 by linarith),
      max_eq_left (show 0 ≤ demand e - 1 by linarith), max_eq_left (show 0 ≤ demand f by linarith)]
  have hi (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      bill 10 u v (demand d) (demand e) (demand f) =
      20 - 2 * demand d - 2 * demand e - demand f + 2*u + v := by
    simp only [bill, charge, stock, add_zero,
      max_eq_left (show 0 ≤ 10 - demand d by linarith),
      max_eq_left (show 0 ≤ 10 - demand d + u - demand e by linarith),
      max_eq_right (show -(10 - demand d + u - demand e) ≤ 0 by linarith),
      max_eq_left (show 0 ≤ 10 - demand d + u - demand e + v - demand f by linarith),
      max_eq_right (show -(10 - demand d + u - demand e + v - demand f) ≤ 0 by linarith)]
    ring
  rw [h₀, h₁, hi a b ha hb, hi 0 0 le_rfl le_rfl]
  constructor
  · linarith
  exact ⟨by linarith, by linarith, by linarith⟩

variable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
def expected (i : ℝ) (a b : Ω → ℝ) (d e f : Ω → Bool) :=
  ∫⁻ w, ENNReal.ofReal (bill i (a w) (b w) (demand (d w)) (demand (e w)) (demand (f w))) ∂P

-- Uniform even in the choice of coupling, hence also for joint with i.i.d. demands and fresh seeds.
theorem expected_gap (a b : Ω → ℝ) (ha : ∀ w, 0 ≤ a w) (hb : ∀ w, 0 ≤ b w)
    (d e f : Ω → Bool) :
    expected P 0 (fun _ => 0) (fun _ => 0) d e f ≤ ENNReal.ofReal 4 ∧
    ENNReal.ofReal 10 ≤ expected P 10 a b d e f := by
  constructor
  · calc
      _ ≤ ∫⁻ _w, ENNReal.ofReal 4 ∂P := by
        apply lintegral_mono
        intro w
        exact ENNReal.ofReal_le_ofReal (separate (d w) (e w) (f w) (a w) (b w) (ha w) (hb w)).1
      _ = _ := by simp
  · calc
      _ = ∫⁻ _w, ENNReal.ofReal 10 ∂P := by simp
      _ ≤ _ := by
        apply lintegral_mono
        intro w
        exact ENNReal.ofReal_le_ofReal (separate (d w) (e w) (f w) (a w) (b w) (ha w) (hb w)).2.1

#print axioms allowed
#print axioms separate
#print axioms expected_gap
end Search490
