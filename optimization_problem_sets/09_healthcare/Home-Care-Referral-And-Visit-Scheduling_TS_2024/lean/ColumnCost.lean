import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
namespace VisitCostColumn
-- At the base with no visits, travel and waiting zero, the master column
-- has the same listed action for two feasible q values with g=q.
def eligibleHours (shift q g : ℝ) : Prop := 0 ≤ q ∧ q ≤ shift ∧ g = q
def variableCharge (Q q : ℝ) : ℝ := Q*q
theorem same_listed_action_can_have_two_costs (Q : ℝ) (positive : 0 < Q) :
    eligibleHours 1 0 0 ∧ eligibleHours 1 1 1 ∧ variableCharge Q 0 ≠ variableCharge Q 1 := by
  simpa [eligibleHours, variableCharge] using (ne_of_lt positive)
end VisitCostColumn
