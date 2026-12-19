import Contract
import Lean.Elab.Tactic.Omega

namespace Standard

-- Source: L36
-- Scope: Realized lost sales in one period for nonnegative integer demand and available stock.
abbrev Input := Contract.Input

def domain (x : Input) : Prop := 0 ≤ x.demand ∧ 0 ≤ x.stock ∧ 0 ≤ x.lost

def row (x : Input) : Prop := x.lost = max (x.demand - x.stock) 0

def pass : Input := { demand := 8, stock := 5, lost := 3 }
def fail : Input := { demand := 8, stock := 5, lost := 4 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

theorem row_reformulation (x : Input) : row x ↔ x.lost + min x.demand x.stock = x.demand := by
  unfold row
  by_cases h : x.demand ≤ x.stock
  · rw [Int.min_eq_left h, Int.max_eq_right (by omega)]; omega
  · rw [Int.min_eq_right (by omega), Int.max_eq_left (by omega)]; omega

end Standard
