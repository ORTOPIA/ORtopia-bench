import Contract

-- P0045
-- Source: L32
-- Scope: One ordered pair of groups and one treatment in the fairness bound L32–35. Compare average allocations on a common grid with lambda = 1 and g = 0.

namespace Standard

abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 < x.firstSize ∧ 0 < x.secondSize ∧ 0 < x.grid ∧ x.firstTotal ≤ x.firstSize * x.grid ∧ x.secondTotal ≤ x.secondSize * x.grid

def row (x : Input) : Prop :=
  x.firstTotal * x.secondSize ≤ x.secondTotal * x.firstSize

def pass : Input :=
  { firstTotal := 2, secondTotal := 3, firstSize := 2, secondSize := 3, grid := 2 }

def fail : Input :=
  { firstTotal := 2, secondTotal := 2, firstSize := 2, secondSize := 3, grid := 2 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
