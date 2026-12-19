import Contract

namespace Standard

-- Source: L27
-- Scope: One traffic link at one time step. Occupancy equals queued plus moving vehicles and is bounded by the link capacity.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.queued ∧
  0 ≤ x.moving ∧
  0 ≤ x.occupancy ∧
  0 ≤ x.capacity

def row (x : Input) : Prop :=
  x.occupancy ≤ x.capacity ∧ x.occupancy = x.queued + x.moving

def pass : Input := { queued := 4, moving := 2, occupancy := 6, capacity := 6 }
def fail : Input := { queued := 4, moving := 2, occupancy := 5, capacity := 6 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
