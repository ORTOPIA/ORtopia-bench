import Contract

-- P0278
-- Source: L32
-- Scope: One consecutive pair of factory visits of the same vehicle. Integral departure, arrival and travel times; idle time is allowed while advancing to the next visit.

namespace Standard

abbrev Input := Contract.Input

def domain (_ : Input) : Prop :=
  True

def row (x : Input) : Prop :=
  x.departure + x.travel ≤ x.arrival

def pass : Input :=
  { departure := 2, travel := 4, arrival := 7 }

def fail : Input :=
  { departure := 2, travel := 4, arrival := 5 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
