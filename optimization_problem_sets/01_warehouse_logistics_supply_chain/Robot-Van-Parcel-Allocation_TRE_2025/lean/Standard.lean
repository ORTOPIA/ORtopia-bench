import Contract

namespace Standard

-- Scope: One parcel with fixed delivery zone and one eligible robot. The binary van and robot choices are exclusive; excess weight or size forces van service. Dimensions are whole units.
-- Source: L18
abbrev Input := Contract.Input

def domain (v : Input) : Prop :=
  v.van ≤ 1 ∧ v.robot ≤ 1

def row (v : Input) : Prop :=
  v.van + v.robot = 1 ∧ ((v.limitWeight < v.weight ∨ v.limitSize < v.size) → v.van = 1)

def pass : Input := ⟨10, 10, 5, 5, 0, 1⟩
def fail : Input := ⟨11, 10, 5, 5, 0, 1⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

end Standard
