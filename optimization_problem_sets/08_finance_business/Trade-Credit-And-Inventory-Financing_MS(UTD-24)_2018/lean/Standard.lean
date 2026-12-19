import Contract

namespace Standard

-- Source: L14
-- Scope: Unit contract price ordering, with cost, cash price and trade price represented as nonnegative rational numerators over a common positive denominator. Retail price is normalized to one.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.unitCost ∧
  0 ≤ x.cashPrice ∧
  0 ≤ x.tradePrice ∧
  0 < x.denom

def row (x : Input) : Prop :=
  x.unitCost ≤ x.cashPrice ∧ x.cashPrice ≤ x.tradePrice ∧ x.tradePrice ≤ x.denom

def pass : Input := { unitCost := 2, cashPrice := 3, tradePrice := 5, denom := 5 }
def fail : Input := { unitCost := 2, cashPrice := 5, tradePrice := 3, denom := 5 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
