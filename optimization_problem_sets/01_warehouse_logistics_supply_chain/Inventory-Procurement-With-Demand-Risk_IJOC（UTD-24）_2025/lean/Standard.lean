import Contract

namespace Standard

-- Scope: Scenario-count cut for N=10 and epsilon=1/5, so floor(N epsilon)=2. selected counts binary flags; positiveRadius denotes the predicate theta>0.
-- Source: L63
abbrev Input := Contract.Input

def domain (v : Input) : Prop :=
  v.selected ≤ 10 ∧ v.positiveRadius ≤ 1

def row (v : Input) : Prop :=
  8 + v.positiveRadius ≤ v.selected

def pass : Input := ⟨8, 0⟩
def fail : Input := ⟨8, 1⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

/-- Alternative formulation. A positive radius raises the required count from eight to nine. -/
theorem alternative_iff (v : Input) (h : domain v) :
    row v ↔ ((v.positiveRadius = 0 ∧ v.selected ≥ 8) ∨ (v.positiveRadius = 1 ∧ v.selected ≥ 9)) := by
  unfold domain at h
  unfold row
  omega

end Standard
