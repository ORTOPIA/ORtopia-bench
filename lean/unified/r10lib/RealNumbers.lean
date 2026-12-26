import R8
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
set_option autoImplicit false
open scoped BigOperators
noncomputable section
variable (R : Type) [LinearOrderedCommRing R]

/-- The pilot dictionary is instantiated by the ambient ordered ring.
    Numeric decisions use this same ring in every coordinate. -/
abbrev numbers : Pilot.Numbers :=
  ⟨R,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance⟩

/-- The recursive evaluator implements the ordinary vector sum for
    arbitrary lengths, including the empty index set. -/
theorem sum_standard (n : Nat) (f : Fin n → R) : Pilot.sum n f = ∑ i, f i := by
  induction n with
  | zero => exact (Fin.sum_univ_zero f).symm
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    exact congrArg (fun v => v + f (Fin.last n)) (ih (fun i => f i.castSucc))

theorem law_bit : (0 : R) ≠ 1 := zero_ne_one
theorem law_timesOne : ∀ a : R, 1 * a = a := one_mul
theorem law_timesZero : ∀ a : R, 0 * a = 0 := zero_mul
theorem law_zeroRight : ∀ a : R, a * 0 = 0 := mul_zero
theorem law_unit : ∀ a : R, 0 + a = a := zero_add
theorem law_unitRight : ∀ a : R, a + 0 = a := add_zero
theorem law_minusOne : (1 : R) - 1 = 0 := sub_self _
theorem law_minusZero : (1 : R) - 0 = 1 := sub_zero _
theorem law_refl : ∀ a : R, a ≤ a := fun _ => le_rfl
theorem law_zeroOne : (0 : R) ≤ 1 := zero_le_one
theorem law_notOneZero : ¬ (1 : R) ≤ 0 := not_le_of_gt zero_lt_one
theorem law_comm : ∀ a b : R, a*b = b*a := mul_comm
theorem law_mulOrder : ∀ a b c : R, a*b*c = a*(b*c) := mul_assoc
theorem law_distribute : ∀ a b c : R, a*(b-c) = a*b - a*c := mul_sub
theorem law_swapSub (a b : R) : 0-a+b = b-a := by ring
theorem law_regroup (a b c d e : R) : (a-b + (c-d)) - e = 0-e+a-b-d+c := by ring
theorem law_move (n : Nat) (c : R) (f : Fin n → R) :
    c * Pilot.sum n f = Pilot.sum n (fun i => c * f i) := by
  simp only [sum_standard,Finset.mul_sum]
theorem law_split (n : Nat) (f g : Fin n → R) :
    Pilot.sum n (fun i => f i - g i) = Pilot.sum n f - Pilot.sum n g := by
  simp only [sum_standard,Finset.sum_sub_distrib]
theorem law_sumPlus (n : Nat) (f g : Fin n → R) :
    Pilot.sum n f + Pilot.sum n g = Pilot.sum n (fun i => f i + g i) := by
  simp only [sum_standard,Finset.sum_add_distrib]
theorem law_sumZero (n : Nat) : Pilot.sum n (fun _ => (0 : R)) = 0 := by
  simp only [sum_standard,Finset.sum_const_zero]
theorem law_sumNonnegative (n : Nat) (f : Fin n → R)
    (h : ∀ i, 0 ≤ f i) (hz : Pilot.sum n f = 0) (i : Fin n) : f i = 0 := by
  rw [sum_standard] at hz
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => h j)).mp hz i (Finset.mem_univ i)
