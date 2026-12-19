import Contract

namespace Standard

-- Scope: Profit division with supplier share in hundredths. Retain signed integral aggregate and party profits, unit wholesale price, unit production cost and whole-unit capacity; both party equations are scaled by 100.
-- Source: L36
abbrev Input := Contract.Input

def domain (v : Input) : Prop :=
  0 ≤ v.share ∧ v.share ≤ 100 ∧ 0 ≤ v.unitWholesale ∧ 0 ≤ v.unitCost ∧ 0 ≤ v.capacity

def row (v : Input) : Prop :=
  100 * v.retailer = (100 - v.share) * v.total ∧ 100 * v.supplier = v.share * v.total + 100 * (v.unitWholesale - v.unitCost) * v.capacity

def pass : Input := ⟨25, 12, 6, 4, 3, 9, 9⟩
def fail : Input := ⟨25, 12, 6, 4, 3, 9, 3⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

end Standard
