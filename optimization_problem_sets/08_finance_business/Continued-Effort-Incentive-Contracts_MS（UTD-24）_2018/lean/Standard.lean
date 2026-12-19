import Contract
import Lean.Elab.Tactic.Omega

namespace Standard

-- Source: L31
-- Scope: Cross-multiplied assumption (2) on the integer slice, with positive rate difference.
abbrev Input := Contract.Input

def domain (x : Input) : Prop := 0 ≤ x.low ∧ x.low < x.high ∧ 0 < x.cost ∧ 0 ≤ x.revenue

def row (x : Input) : Prop := x.cost ≤ x.revenue * (x.high - x.low)

def pass : Input := { revenue := 3, high := 5, low := 3, cost := 6 }
def fail : Input := { revenue := 3, high := 5, low := 3, cost := 7 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

theorem margin_form (x : Input) : row x ↔ (0 ≤ x.revenue * (x.high - x.low) - x.cost) := by
  unfold row
  omega

end Standard
