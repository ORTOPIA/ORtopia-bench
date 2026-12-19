import Contract
import Lean.Elab.Tactic.Omega

namespace Standard

-- Source: L29
-- Scope: Within a season, an observed sale consumes one unit; compare opening and next inventories away from the reset boundary.
abbrev Input := Contract.Input

def domain (x : Input) : Prop := 0 ≤ x.opening ∧ 0 ≤ x.sale ∧ 0 ≤ x.nextStock ∧ x.sale ≤ 1 ∧ x.sale ≤ x.opening

def row (x : Input) : Prop := x.nextStock = x.opening - x.sale

def pass : Input := { opening := 3, sale := 1, nextStock := 2 }
def fail : Input := { opening := 3, sale := 1, nextStock := 3 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

theorem row_reformulation (x : Input) : row x ↔ x.nextStock + x.sale = x.opening := by
  unfold row
  omega

end Standard
