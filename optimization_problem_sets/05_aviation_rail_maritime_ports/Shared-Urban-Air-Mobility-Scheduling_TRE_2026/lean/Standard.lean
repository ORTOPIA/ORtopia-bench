import Contract

namespace Standard

-- Scope: One aircraft and flight slot, using whole energy units. Consumption is the aggregate over selected arcs in that slot.
-- Source: L30
abbrev Input := Contract.Input

def domain (_ : Input) : Prop :=
  True

def row (v : Input) : Prop :=
  v.current + v.usage = v.previous + v.charge

def pass : Input := ⟨9, 2, 4, 7⟩
def fail : Input := ⟨9, 2, 4, 6⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

/-- Alternative formulation. The energy used fits the pre-flight charge, and the residual is the next state. -/
theorem alternative_iff (v : Input) (h : domain v) :
    row v ↔ (v.usage ≤ v.previous + v.charge ∧ v.current = v.previous + v.charge - v.usage) := by
  unfold domain at h
  unfold row
  omega

end Standard
