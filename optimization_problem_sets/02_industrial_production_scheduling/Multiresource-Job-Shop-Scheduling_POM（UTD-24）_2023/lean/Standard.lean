import Contract

namespace Standard

-- Source: L75
-- Scope: Precedence (6) for a predecessor operation and its successor in integer time.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.priorStart ∧
  0 ≤ x.priorDuration ∧
  0 ≤ x.nextStart

def row (x : Input) : Prop :=
  x.priorStart + x.priorDuration ≤ x.nextStart

def pass : Input := { priorStart := 4, priorDuration := 3, nextStart := 7 }
def fail : Input := { priorStart := 4, priorDuration := 3, nextStart := 6 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
