import Proof
import Mathlib.Analysis.SpecialFunctions.Integrals
open MeasureTheory
set_option linter.unusedVariables false
namespace H19
theorem integrateStep (a t C : ℝ) (ha : 0 ≤ a) (ht : 0 ≤ t) (n : ℕ) :
    (∫ u in a..(a+t), Real.exp (-u) * (Real.exp (-(a+t-u)) * (a+t-u)^n / (Nat.factorial n : ℝ) * C)) =
      Real.exp (-a) * (Real.exp (-t) * t^(n+1) / (Nat.factorial (n+1) : ℝ) * C) := by
  have eq (u : ℝ) : Real.exp (-u) * (Real.exp (-(a+t-u)) * (a+t-u)^n / (Nat.factorial n : ℝ) * C) =
      (Real.exp (-a) * Real.exp (-t) * C / (Nat.factorial n : ℝ)) * (a+t-u)^n := by
    have e : Real.exp (-u) * Real.exp (-(a+t-u)) = Real.exp (-a) * Real.exp (-t) := by
      rw [← Real.exp_add,← Real.exp_add,show -u + -(a+t-u) = -a + -t by ring]
    rw [← e]
    ring
  simp only [eq]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^n) (a+t),sub_self,
    show a+t-a=t by ring,integral_pow,zero_pow (Nat.succ_ne_zero _),sub_zero,
    Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring
end H19
#print axioms H19.integrateStep
#check H19.integrateStep
