import Contract
import Lean.Elab.Tactic.Omega

namespace Standard

-- Source: L14
-- Scope: The order-up-to level censors demand. At one history verify recorded sales on the nonnegative integer grid.
abbrev Input := Contract.Input

def domain (x : Input) : Prop := 0 ≤ x.demand ∧ 0 ≤ x.level ∧ 0 ≤ x.sold

def row (x : Input) : Prop := x.sold = min x.demand x.level

def pass : Input := { demand := 9, level := 5, sold := 5 }
def fail : Input := { demand := 9, level := 5, sold := 4 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

theorem row_reformulation (x : Input) : row x ↔ x.demand - x.sold = max (x.demand - x.level) 0 := by
  unfold row
  by_cases h : x.demand ≤ x.level
  · rw [Int.min_eq_left h, Int.max_eq_right (by omega)]; omega
  · rw [Int.min_eq_right (by omega), Int.max_eq_left (by omega)]; omega

end Standard
