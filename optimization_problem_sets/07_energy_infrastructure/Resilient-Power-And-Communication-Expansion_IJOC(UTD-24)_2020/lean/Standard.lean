import Contract

namespace Standard

-- Scope: Active and reactive lossless power balance across the two ends of one physical line, for one scenario and phase, on a signed integer grid.
-- Source: L120
abbrev Input := Contract.Input

def domain (_ : Input) : Prop :=
  True

def row (v : Input) : Prop :=
  v.activeI + v.activeJ = 0 ∧ v.reactiveI + v.reactiveJ = 0

def pass : Input := ⟨7, -7, -2, 2⟩
def fail : Input := ⟨7, -7, -2, -2⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

/-- Alternative formulation. Read the measurements at one line end as the negatives of the other end. -/
theorem alternative_iff (v : Input) (h : domain v) :
    row v ↔ (v.activeJ = -v.activeI ∧ v.reactiveJ = -v.reactiveI) := by
  unfold domain at h
  unfold row
  omega

end Standard
