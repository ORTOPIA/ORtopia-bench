import AllocationVariants
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv

namespace AllocationDomain

-- Two customers on one route. Both demands equal one with probability one,
-- the vehicle starts with one unit, and the required collective fill rate is 1/2.
-- With the second customer last, the two rates are x and 1-x.
def meetsTarget (x : ℝ) : Prop :=
  0 ≤ x ∧ x ≤ 1 ∧ (1:ℝ)/2 ≤ x ∧ (1:ℝ)/2 ≤ 1-x

theorem continuous_allocation : ∃ x : ℝ, meetsTarget x := by
  refine ⟨(1:ℝ)/2, ?_⟩
  norm_num [meetsTarget]

theorem indivisible_allocation : ¬ ∃ n : Nat, n ≤ 1 ∧ meetsTarget (n : ℝ) := by
  rintro ⟨n, hn, hx⟩
  have h : n = 0 ∨ n = 1 := by omega
  rcases h with rfl | rfl <;> norm_num [meetsTarget] at hx

end AllocationDomain
