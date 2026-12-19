import Contract
import Lean.Elab.Tactic.Omega

namespace Standard

-- Source: L15
-- Scope: Order-up-to level covers opening inventory at one store and period, on the nonnegative integer grid.
abbrev Input := Contract.Input

def domain (x : Input) : Prop := 0 ≤ x.stock ∧ 0 ≤ x.level

def row (x : Input) : Prop := x.stock ≤ x.level

def pass : Input := { stock := 3, level := 5 }
def fail : Input := { stock := 3, level := 2 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

theorem row_reformulation (x : Input) : row x ↔ 0 ≤ x.level - x.stock := by
  unfold row
  omega

end Standard
