import Contract

namespace Standard

-- Scope: One driver type at a fixed time and sample path. Natural counts aggregate arrivals, abandonments and completed matches over all passenger types.
-- Source: L24
abbrev Input := Contract.Input

def domain (_ : Input) : Prop :=
  True

def row (v : Input) : Prop :=
  v.remaining + v.abandonments + v.completedMatches = v.initial + v.arrivals

def pass : Input := ⟨2, 3, 1, 3, 1⟩
def fail : Input := ⟨2, 3, 1, 3, 2⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

/-- Alternative formulation. Recover aggregate completed matches by subtracting abandonments and the remaining pool, with explicit nonnegative balance. -/
theorem alternative_iff (v : Input) (h : domain v) :
    row v ↔ (v.abandonments + v.remaining ≤ v.initial + v.arrivals ∧ v.completedMatches = v.initial + v.arrivals - v.abandonments - v.remaining) := by
  unfold domain at h
  unfold row
  omega

end Standard
