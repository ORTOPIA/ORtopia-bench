import Contract

namespace Standard

-- Scope: One robot, shelf and SKU. Whole-unit quantity is linked to the operation flag and inventory, and to the visit flag by the constraint at line 47.
-- Source: L46
abbrev Input := Contract.Input

def domain (v : Input) : Prop :=
  v.operated ≤ 1 ∧ v.visited ≤ 1

def row (v : Input) : Prop :=
  v.operated ≤ v.picked ∧ v.picked ≤ v.stock * v.operated ∧ v.picked ≤ v.stock * v.visited

def pass : Input := ⟨3, 4, 1, 1⟩
def fail : Input := ⟨3, 4, 0, 1⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

end Standard
