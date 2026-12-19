import Contract

namespace Standard

-- Scope: One vehicle type at one depot. Number of selected bus departures at s_c equals returns at f_c across all trips.
-- Source: L43
abbrev Input := Contract.Input

def domain (_ : Input) : Prop :=
  True

def row (v : Input) : Prop :=
  v.departures = v.returns

def pass : Input := ⟨2, 2⟩
def fail : Input := ⟨2, 1⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

/-- Alternative formulation. An aggregate mismatch is absent in both directions. -/
theorem alternative_iff (v : Input) (h : domain v) :
    row v ↔ (v.departures ≤ v.returns ∧ v.returns ≤ v.departures) := by
  unfold domain at h
  unfold row
  omega

end Standard
