import Contract

namespace Standard

-- Source: L45
-- Scope: Idle-time lower bound at one admissible pair of indices, using integer appointment and predecessor-completion times.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.idle ∧
  0 ≤ x.appointment ∧
  0 ≤ x.priorCompletion

def row (x : Input) : Prop :=
  x.appointment - x.priorCompletion ≤ x.idle

def pass : Input := { idle := 2, appointment := 7, priorCompletion := 5 }
def fail : Input := { idle := 1, appointment := 7, priorCompletion := 5 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
