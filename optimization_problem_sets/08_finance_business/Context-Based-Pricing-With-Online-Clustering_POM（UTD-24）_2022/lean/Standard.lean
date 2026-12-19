import Contract
import Lean.Elab.Tactic.Omega

namespace Standard

-- Source: L16
-- Scope: Both endpoints of the admissible price interval for the posted price of one product on the nonnegative integer grid.
abbrev Input := Contract.Input

def domain (x : Input) : Prop := 0 ≤ x.lower ∧ 0 ≤ x.upper ∧ 0 ≤ x.price ∧ x.lower < x.upper

def row (x : Input) : Prop := x.lower ≤ x.price ∧ x.price ≤ x.upper

def pass : Input := { lower := 2, upper := 7, price := 4 }
def fail : Input := { lower := 2, upper := 7, price := 8 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

theorem row_reformulation (x : Input) : row x ↔ 0 ≤ x.price - x.lower ∧ x.price - x.lower ≤ x.upper - x.lower := by
  unfold row
  omega

end Standard
