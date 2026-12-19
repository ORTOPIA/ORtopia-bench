import Contract

namespace Standard

-- Scope: Positive-part graph equality at one dummy destination and risk component; w is a signed integer and u is nonnegative integral.
-- Source: L118
abbrev Input := Contract.Input

def domain (v : Input) : Prop :=
  0 ≤ v.positivePart

def row (v : Input) : Prop :=
  v.positivePart = max v.exposure 0

def pass : Input := ⟨-3, 0⟩
def fail : Input := ⟨-3, 3⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

/-- Alternative formulation. Use the two branches of the positive-part graph. -/
theorem alternative_iff (v : Input) (h : domain v) :
    row v ↔ ((v.exposure ≤ 0 ∧ v.positivePart = 0) ∨ (0 ≤ v.exposure ∧ v.positivePart = v.exposure)) := by
  unfold domain at h
  unfold row
  omega

end Standard
