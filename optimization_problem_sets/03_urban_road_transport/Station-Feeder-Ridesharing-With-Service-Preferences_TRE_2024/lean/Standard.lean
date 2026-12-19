import Contract

-- P0081
-- Source: L49
-- Scope: Load definition and vehicle capacity for two request groups assigned to a given feeder vehicle. b flags take their route-consistent binary values and passenger counts are positive.

namespace Standard

abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  x.assignedA ≤ 1 ∧ x.assignedB ≤ 1 ∧ 0 < x.partyA ∧ 0 < x.partyB

def row (x : Input) : Prop :=
  x.load = x.partyA * x.assignedA + x.partyB * x.assignedB ∧ x.load ≤ x.capacity

def pass : Input :=
  { partyA := 3, partyB := 2, assignedA := 1, assignedB := 1, load := 5, capacity := 5 }

def fail : Input :=
  { partyA := 3, partyB := 2, assignedA := 1, assignedB := 1, load := 5, capacity := 4 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
