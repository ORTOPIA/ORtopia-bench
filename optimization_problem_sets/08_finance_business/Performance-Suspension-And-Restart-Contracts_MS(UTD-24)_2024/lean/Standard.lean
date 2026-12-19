import Contract
import Lean.Elab.Tactic.Omega

namespace Standard

-- Source: L45
-- Scope: Pointwise limited liability: an integer flow rate covers effort cost in working mode; suspended mode is encoded by zero.
abbrev Input := Contract.Input

def domain (x : Input) : Prop := (x.working = 0 ∨ x.working = 1) ∧ 0 ≤ x.rate ∧ 0 < x.effortCost

def row (x : Input) : Prop := x.effortCost * x.working ≤ x.rate

def pass : Input := { working := 1, rate := 4, effortCost := 4 }
def fail : Input := { working := 1, rate := 3, effortCost := 4 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

theorem margin_form (x : Input) : row x ↔ (0 ≤ x.rate - x.effortCost * x.working) := by
  unfold row
  omega

end Standard
