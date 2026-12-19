import Contract

-- P0122
-- Source: L22
-- Scope: Single route with two distinct customers. Each integral demand individually fits the vehicle; the route must handle their combined demand.

namespace Standard

abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  x.demandA ≤ x.capacity ∧ x.demandB ≤ x.capacity

def row (x : Input) : Prop :=
  x.demandA + x.demandB ≤ x.capacity

def pass : Input :=
  { demandA := 3, demandB := 4, capacity := 7 }

def fail : Input :=
  { demandA := 3, demandB := 4, capacity := 6 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
