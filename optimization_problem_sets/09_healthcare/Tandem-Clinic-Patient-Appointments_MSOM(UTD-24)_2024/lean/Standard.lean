import Contract

namespace Standard

-- Scope: Total waiting of one patient in one scenario across two stations, in nonnegative time slots. Releases precede the corresponding service starts.
-- Source: L35-L41
abbrev Input := Contract.Input

def domain (v : Input) : Prop :=
  v.releasedA ≤ v.startA ∧ v.releasedB ≤ v.startB

def row (v : Input) : Prop :=
  v.waiting + v.releasedA + v.releasedB = v.startA + v.startB

def pass : Input := ⟨1, 3, 5, 8, 5⟩
def fail : Input := ⟨1, 3, 5, 8, 4⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

/-- Alternative formulation. Sum the two individual waiting times. -/
theorem alternative_iff (v : Input) (h : domain v) :
    row v ↔ (v.waiting = (v.startA - v.releasedA) + (v.startB - v.releasedB)) := by
  unfold domain at h
  unfold row
  omega

end Standard
