import Contract

namespace Standard

-- Source: L24
-- Scope: Frequency bound (3) for one service and vehicle type, using integer positive assignment and frequency and a positive integer multiplier W.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 < x.frequency ∧
  0 < x.multiplier ∧
  0 < x.allocated

def row (x : Input) : Prop :=
  x.frequency ≤ x.multiplier * x.allocated

def pass : Input := { frequency := 6, multiplier := 3, allocated := 2 }
def fail : Input := { frequency := 7, multiplier := 3, allocated := 2 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
