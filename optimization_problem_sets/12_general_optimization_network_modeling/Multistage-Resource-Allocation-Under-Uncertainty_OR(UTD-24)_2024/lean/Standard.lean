import Contract

namespace Standard

-- Source: L53
-- Scope: One scalar state-balance row (1b) at a fixed history having positive probability. Current and previous states each have one signed integer coordinate; matrix entries and the RHS are integers.
abbrev Input := Contract.Input

def domain (_ : Input) : Prop :=
  True

def row (x : Input) : Prop :=
  x.currentCoef * x.current + x.previousCoef * x.previous = x.rhs

def pass : Input := { currentCoef := 2, current := 3, previousCoef := -1, previous := 4, rhs := 2 }
def fail : Input := { currentCoef := 2, current := 3, previousCoef := -1, previous := 4, rhs := 3 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
