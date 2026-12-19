import Contract

namespace Standard

-- Source: L56
-- Scope: Generator operating band (one period), on integral generation and bounds. Production limits scale with commitment.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  (x.online = 0 ∨ x.online = 1) ∧
  0 ≤ x.minimum ∧
  0 ≤ x.maximum ∧
  0 ≤ x.generation ∧
  x.minimum ≤ x.maximum

def row (x : Input) : Prop :=
  x.minimum * x.online ≤ x.generation ∧ x.generation ≤ x.maximum * x.online

def pass : Input := { online := 1, minimum := 2, maximum := 5, generation := 2 }
def fail : Input := { online := 0, minimum := 2, maximum := 5, generation := 1 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
