import Contract

namespace Standard

-- Scope: An infeasible maintenance schedule on three distinct components, one forbidden start period per component. The cut excludes exactly simultaneous agreement on all three.
-- Source: L60
abbrev Input := Contract.Input

def domain (v : Input) : Prop :=
  v.matchA ≤ 1 ∧ v.matchB ≤ 1 ∧ v.matchC ≤ 1

def row (v : Input) : Prop :=
  v.matchA + v.matchB + v.matchC ≤ 2

def pass : Input := ⟨1, 0, 1⟩
def fail : Input := ⟨1, 1, 1⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

/-- Alternative formulation. At least one component diverges from the forbidden schedule. -/
theorem alternative_iff (v : Input) (h : domain v) :
    row v ↔ (v.matchA = 0 ∨ v.matchB = 0 ∨ v.matchC = 0) := by
  unfold domain at h
  unfold row
  omega

end Standard
