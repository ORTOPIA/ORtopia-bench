import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
namespace AtHiring
-- mu0=1, mu=2, b=1, rho=1, first arrival hires without a bonus.
theorem utility_rates : (1:ℝ)-1+2*1=2 ∧ (1:ℝ)+1*1=2 ∧ (2:ℝ)+1*0=2 := by norm_num
theorem first_event : ¬ (((2:ℝ)+0-2) ≥ 1/(2-1)) := by norm_num
theorem later_events : (((2:ℝ)+1-2) ≥ 1/(2-1)) := by norm_num
#print axioms first_event
#print axioms later_events
#print axioms utility_rates
end AtHiring
