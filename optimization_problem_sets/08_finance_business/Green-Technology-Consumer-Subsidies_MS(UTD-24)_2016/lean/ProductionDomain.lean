import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
namespace ProductionDomain
-- At p=0 and c=1 the supplier payoff p E[sales] - c q is simply -q.
-- Whether production has a lower bound changes the supplier response itself.
def payoff (sales : ℝ → ℝ) (q : ℝ) := 0 * sales q - 1*q
theorem unbounded_with_signed_quantity (sales : ℝ → ℝ) (bound : ℝ) :
    ∃ q, bound < payoff sales q := by
  refine ⟨-bound-1, ?_⟩
  simp [payoff]
theorem nonpositive_for_nonnegative_quantity (sales : ℝ → ℝ) {q : ℝ} (h : 0 ≤ q) :
    payoff sales q ≤ 0 := by simpa [payoff] using h
end ProductionDomain
