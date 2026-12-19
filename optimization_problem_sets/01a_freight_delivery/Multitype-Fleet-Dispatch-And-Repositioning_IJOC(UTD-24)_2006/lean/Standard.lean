import Contract

namespace Standard

-- Scope: At a fixed origin, vehicle type and time, all available vehicles must be dispatched. Empty and loaded moves aggregate over all destinations, including a hold move when represented in the input.
-- Source: L25
abbrev Input := Contract.Input

def domain (_ : Input) : Prop :=
  True

def row (v : Input) : Prop :=
  v.emptyMoves + v.loadedMoves = v.available

def pass : Input := ⟨2, 4, 6⟩
def fail : Input := ⟨2, 4, 7⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

/-- Alternative formulation. Loaded moves use the fleet remaining after empty dispatch. -/
theorem alternative_iff (v : Input) (h : domain v) :
    row v ↔ (v.emptyMoves ≤ v.available ∧ v.loadedMoves = v.available - v.emptyMoves) := by
  unfold domain at h
  unfold row
  omega

end Standard
