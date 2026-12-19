import Contract

-- P0015
-- Source: L41
-- Scope: Fleet bound for two candidate day-ahead itineraries; both selections are binary.

namespace Standard

abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  x.first ≤ 1 ∧ x.second ≤ 1

def row (x : Input) : Prop :=
  x.first + x.second ≤ x.fleet

def pass : Input :=
  { first := 1, second := 1, fleet := 2 }

def fail : Input :=
  { first := 1, second := 1, fleet := 1 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
