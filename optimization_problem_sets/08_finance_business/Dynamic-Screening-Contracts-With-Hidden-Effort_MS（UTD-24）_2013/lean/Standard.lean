import Contract
import Lean.Elab.Tactic.Omega

namespace Standard

-- Source: L25
-- Scope: Integer initial-utility comparison in the two-hire branch, conditional on credible contract pairs.
abbrev Input := Contract.Input

def domain (x : Input) : Prop := 0 ≤ x.reserve

def row (x : Input) : Prop := x.reserve ≤ x.bad ∧ x.badOther ≤ x.bad ∧ x.goodOther ≤ x.good

def pass : Input := { bad := 3, good := 6, badOther := 2, goodOther := 6, reserve := 2 }
def fail : Input := { bad := 3, good := 6, badOther := 4, goodOther := 6, reserve := 2 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

theorem margin_form (x : Input) : row x ↔ (0 ≤ x.bad - x.reserve ∧ 0 ≤ x.bad - x.badOther ∧ 0 ≤ x.good - x.goodOther) := by
  unfold row
  omega

end Standard
