import Contract

-- P0409
-- Source: L62
-- Scope: Fleet allocation at one depot across the model's two lines. Integral line allocations cannot exceed the vehicles assigned to the depot.

namespace Standard

abbrev Input := Contract.Input

def domain (_ : Input) : Prop :=
  True

def row (x : Input) : Prop :=
  x.lineOne + x.lineTwo ≤ x.depotFleet

def pass : Input :=
  { lineOne := 2, lineTwo := 3, depotFleet := 5 }

def fail : Input :=
  { lineOne := 2, lineTwo := 3, depotFleet := 4 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
