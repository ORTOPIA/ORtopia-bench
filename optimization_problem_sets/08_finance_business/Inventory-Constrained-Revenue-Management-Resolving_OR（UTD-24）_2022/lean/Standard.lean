import Contract
import Lean.Elab.Tactic.Omega

namespace Standard

-- Source: L17
-- Scope: Inventory-capped sales for one product in (1); demand, stock and sales lie on a nonnegative integer grid.
abbrev Input := Contract.Input

def domain (x : Input) : Prop := 0 ≤ x.stock ∧ 0 ≤ x.demand ∧ 0 ≤ x.sold

def row (x : Input) : Prop := x.sold = min x.demand x.stock

def pass : Input := { stock := 3, demand := 7, sold := 3 }
def fail : Input := { stock := 3, demand := 7, sold := 2 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

theorem row_reformulation (x : Input) : row x ↔ (x.sold ≤ x.demand ∧ x.sold ≤ x.stock) ∧ (x.sold = x.demand ∨ x.sold = x.stock) := by
  unfold row
  by_cases h : x.demand ≤ x.stock
  · rw [Int.min_eq_left h]; omega
  · rw [Int.min_eq_right (by omega)]; omega

end Standard
