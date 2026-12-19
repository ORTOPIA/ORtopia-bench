import Contract

namespace Standard

-- Source: L18
-- Scope: One component of the linear predicted-state update (14c), with the evaluated state and input dot products given in common signed units. This row fixes the follower and the prediction step.
abbrev Input := Contract.Input

def domain (_ : Input) : Prop :=
  True

def row (x : Input) : Prop :=
  x.nextState = x.stateTerm + x.inputTerm

def pass : Input := { stateTerm := 12, inputTerm := -3, nextState := 9 }
def fail : Input := { stateTerm := 12, inputTerm := -3, nextState := 10 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
