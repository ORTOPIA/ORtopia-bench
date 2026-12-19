import Contract

-- P0448
-- Source: L117
-- Scope: Admissible booking controls (L117–119), with one resource and two request classes. Only the arriving class consumes capacity, so the two component bounds apply separately.

namespace Standard

abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  x.acceptA ≤ 1 ∧ x.acceptB ≤ 1

def row (x : Input) : Prop :=
  x.requirementA * x.acceptA ≤ x.remaining ∧ x.requirementB * x.acceptB ≤ x.remaining

def pass : Input :=
  { remaining := 2, requirementA := 2, requirementB := 2, acceptA := 1, acceptB := 1 }

def fail : Input :=
  { remaining := 1, requirementA := 2, requirementB := 2, acceptA := 1, acceptB := 1 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
