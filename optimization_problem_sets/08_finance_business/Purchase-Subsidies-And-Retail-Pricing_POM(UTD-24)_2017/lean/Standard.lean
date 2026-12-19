import Contract

namespace Standard

-- Scope: Realized retailer profit for one demand observation under the purchase subsidy. Integer quantities, prices, cost and per-unit subsidy; profit may be negative.
-- Source: L54
abbrev Input := Contract.Input

def domain (v : Input) : Prop :=
  0 ≤ v.capacity ∧ 0 ≤ v.demand ∧ 0 ≤ v.price ∧ 0 ≤ v.cost ∧ 0 ≤ v.subsidy

def row (v : Input) : Prop :=
  v.profit = v.price * min v.capacity v.demand - v.cost * v.capacity + v.subsidy * v.capacity

def pass : Input := ⟨7, 4, 6, 4, 1, 3⟩
def fail : Input := ⟨7, 4, 6, 4, 1, 0⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

end Standard
