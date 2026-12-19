import Contract

namespace Standard

-- Source: L43
-- Scope: Departure identity for one trip and visit with integer-valued arrival, dwell, and departure times.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.arrival ∧
  0 ≤ x.dwell ∧
  0 ≤ x.departure

def row (x : Input) : Prop :=
  x.departure = x.arrival + x.dwell

def pass : Input := { arrival := 420, dwell := 3, departure := 423 }
def fail : Input := { arrival := 420, dwell := 3, departure := 420 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
