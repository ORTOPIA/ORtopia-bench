import Contract

namespace Standard

-- Scope: One order has two pickup arcs and two delivery arcs. Match the two selected-arc counts and impose the preceding at-most-one pickup row.
-- Source: L31
abbrev Input := Contract.Input

def domain (v : Input) : Prop :=
  v.pickA ≤ 1 ∧ v.pickB ≤ 1 ∧ v.dropA ≤ 1 ∧ v.dropB ≤ 1

def row (v : Input) : Prop :=
  v.pickA + v.pickB ≤ 1 ∧ v.pickA + v.pickB = v.dropA + v.dropB

def pass : Input := ⟨1, 0, 0, 1⟩
def fail : Input := ⟨1, 0, 0, 0⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

/-- Alternative formulation. The order is either rejected on both legs or picked up and delivered exactly once. -/
theorem alternative_iff (v : Input) (h : domain v) :
    row v ↔ ((v.pickA + v.pickB = 0 ∧ v.dropA + v.dropB = 0) ∨ (v.pickA + v.pickB = 1 ∧ v.dropA + v.dropB = 1)) := by
  unfold domain at h
  unfold row
  omega

end Standard
