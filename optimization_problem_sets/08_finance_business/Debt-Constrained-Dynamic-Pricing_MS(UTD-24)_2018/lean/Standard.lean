import Contract

namespace Standard

-- Source: L52
-- Scope: An interior-period on-hand inventory transition. A customer buys when willingness to pay reaches the posted price; the positive-part operation also applies at zero stock. Monetary coordinates share an integer unit.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.stock ∧ 0 ≤ x.value ∧ 0 ≤ x.price ∧ 0 ≤ x.nextStock

def row (x : Input) : Prop :=
  x.nextStock = max 0 (x.stock - (if x.value ≥ x.price then 1 else 0))

def pass : Input := { stock := 3, value := 5, price := 5, nextStock := 2 }
def fail : Input := { stock := 3, value := 5, price := 5, nextStock := 3 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
