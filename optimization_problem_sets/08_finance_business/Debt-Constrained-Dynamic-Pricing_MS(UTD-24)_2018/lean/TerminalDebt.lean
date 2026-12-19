import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
namespace TerminalDebt
noncomputable section
-- A single customer certainly buys at price 2. With one initial unit and
-- debt 1 the printed revenue uses the inventory after the last period.
def payoff (terminalInventory : Nat) : ℝ :=
  max (2 * (1 - (terminalInventory : ℝ)) - 1) 0
theorem terminal_sale : payoff 0 = 1 := by norm_num [payoff]
theorem terminal_hold : payoff 1 = 0 := by norm_num [payoff]
theorem final_transition_matters : payoff 0 ≠ payoff 1 := by
  rw [terminal_sale, terminal_hold]
  exact one_ne_zero
end
end TerminalDebt
