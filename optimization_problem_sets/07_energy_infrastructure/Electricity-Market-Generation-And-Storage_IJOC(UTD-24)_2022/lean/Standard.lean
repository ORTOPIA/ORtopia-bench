import Contract

namespace Standard

-- Scope: Startup indicator at one scenario-tree transition, combining the lower bound with the upper bounds at lines 68 and 75. Three binary decisions.
-- Source: L61
abbrev Input := Contract.Input

def domain (v : Input) : Prop :=
  v.prevOn ≤ 1 ∧ v.nowOn ≤ 1 ∧ v.startup ≤ 1

def row (v : Input) : Prop :=
  v.nowOn ≤ v.prevOn + v.startup ∧ v.startup ≤ v.nowOn ∧ v.startup + v.prevOn ≤ 1

def pass : Input := ⟨0, 1, 1⟩
def fail : Input := ⟨1, 1, 1⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

/-- Alternative formulation. A startup occurs exactly at an off-to-on transition. -/
theorem alternative_iff (v : Input) (h : domain v) :
    row v ↔ ((v.startup = 1 ↔ v.prevOn = 0 ∧ v.nowOn = 1)) := by
  unfold domain at h
  unfold row
  omega

end Standard
