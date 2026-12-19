import Contract

namespace Standard

-- Scope: A flight between distinct lockers requires at least one drone at its source and a free slot at its destination. Counts are checked immediately before the flight.
-- Source: L54
abbrev Input := Contract.Input

def domain (v : Input) : Prop :=
  v.destinationCount ≤ v.destinationSlots

def row (v : Input) : Prop :=
  0 < v.originCount ∧ v.destinationCount < v.destinationSlots

def pass : Input := ⟨1, 2, 3⟩
def fail : Input := ⟨1, 3, 3⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

/-- Alternative formulation. After a unit movement the source can pay one drone and the receiver can accommodate one. -/
theorem alternative_iff (v : Input) (h : domain v) :
    row v ↔ (1 ≤ v.originCount ∧ v.destinationCount + 1 ≤ v.destinationSlots) := by
  unfold domain at h
  unfold row
  omega

end Standard
