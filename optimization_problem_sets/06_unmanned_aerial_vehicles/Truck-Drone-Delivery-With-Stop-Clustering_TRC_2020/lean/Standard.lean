import Contract

-- P0085
-- Source: L45
-- Scope: Drone range bound (8) for one assignment. Euclidean distance and range take nonnegative integral values; an unassigned pair incurs zero range requirement.

namespace Standard

abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  x.assigned ≤ 1

def row (x : Input) : Prop :=
  x.distance * x.assigned ≤ x.rangeLimit

def pass : Input :=
  { distance := 4, rangeLimit := 4, assigned := 1 }

def fail : Input :=
  { distance := 5, rangeLimit := 4, assigned := 1 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
