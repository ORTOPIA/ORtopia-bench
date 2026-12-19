import Contract
import Lean.Elab.Tactic.Omega

namespace Standard

-- Source: L93
-- Scope: Up-state incentive constraint (7) with zero termination probability, on an integer promise and jump slice; the domain includes the post-jump participation bound.
abbrev Input := Contract.Input

def domain (x : Input) : Prop := 0 ≤ x.promise ∧ 0 < x.threshold ∧ -x.jump ≤ x.promise

def row (x : Input) : Prop := x.jump ≤ -x.threshold

def pass : Input := { jump := (-2), threshold := 2, promise := 3 }
def fail : Input := { jump := (-1), threshold := 2, promise := 3 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

theorem margin_form (x : Input) : row x ↔ (0 ≤ -x.jump - x.threshold) := by
  unfold row
  omega

end Standard
