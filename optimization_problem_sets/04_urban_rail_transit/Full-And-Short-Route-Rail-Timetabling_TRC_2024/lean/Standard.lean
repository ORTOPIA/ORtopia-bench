import Contract

namespace Standard

-- Scope: Fleet count in the two directions, accounting for the number of selected turnback links and the fleet limit. Unit is one trainset.
-- Source: L21
abbrev Input := Contract.Input

def domain (v : Input) : Prop :=
  v.turnbacks ≤ v.outbound + v.inbound

def row (v : Input) : Prop :=
  v.trainsets + v.turnbacks = v.outbound + v.inbound ∧ v.trainsets ≤ v.fleet

def pass : Input := ⟨4, 5, 3, 6, 6⟩
def fail : Input := ⟨4, 5, 3, 6, 5⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

/-- Alternative formulation. A chosen turnback saves exactly one trainset. -/
theorem alternative_iff (v : Input) (h : domain v) :
    row v ↔ (v.trainsets = v.outbound + v.inbound - v.turnbacks ∧ v.outbound + v.inbound ≤ v.fleet + v.turnbacks) := by
  unfold domain at h
  unfold row
  omega

end Standard
