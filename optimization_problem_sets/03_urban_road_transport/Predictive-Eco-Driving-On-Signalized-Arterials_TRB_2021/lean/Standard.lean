import Contract

namespace Standard

-- Source: L23
-- Scope: One coordinate of the dual cross-moment consistency equality at a fixed prediction time. The matrix-times-mean contribution is supplied as an evaluated dot product; all three values are in common signed units.
abbrev Input := Contract.Input

def domain (_ : Input) : Prop :=
  True

def row (x : Input) : Prop :=
  x.dualQ = -x.dualP - x.dotMean

def pass : Input := { dualQ := -5, dualP := 3, dotMean := 2 }
def fail : Input := { dualQ := -4, dualP := 3, dotMean := 2 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
