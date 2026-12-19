import Contract

namespace Standard

-- Scope: A train's consecutive segment start times and horizon, in integer slots indexed from 1. Add the chosen segment duration without exceeding the horizon.
-- Source: L15
abbrev Input := Contract.Input

def domain (v : Input) : Prop :=
  0 < v.startSlot ∧ 0 < v.nextSlot ∧ v.startSlot ≤ v.horizon ∧ v.nextSlot ≤ v.horizon

def row (v : Input) : Prop :=
  v.nextSlot = v.startSlot + v.duration ∧ v.startSlot + v.duration ≤ v.horizon

def pass : Input := ⟨3, 4, 7, 8⟩
def fail : Input := ⟨3, 4, 8, 8⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

/-- Alternative formulation. Measure duration as the difference of the two start slots, explicitly ruling out backwards travel. -/
theorem alternative_iff (v : Input) (h : domain v) :
    row v ↔ (v.startSlot ≤ v.nextSlot ∧ v.nextSlot - v.startSlot = v.duration) := by
  unfold domain at h
  unfold row
  omega

end Standard
