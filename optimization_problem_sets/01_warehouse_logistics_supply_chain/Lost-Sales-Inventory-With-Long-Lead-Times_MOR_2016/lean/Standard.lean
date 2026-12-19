import Contract

namespace Standard

-- Source: L33
-- Scope: Lost sales in one period after receipt of the first pipeline order. The negative part of stock plus arrivals minus demand is the nonnegative unmet quantity. The coordinates use whole units.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.stock ∧ 0 ≤ x.arrival ∧ 0 ≤ x.demand ∧ 0 ≤ x.lost

def row (x : Input) : Prop :=
  x.lost = max 0 (x.demand - x.stock - x.arrival)

def pass : Input := { stock := 2, arrival := 3, demand := 8, lost := 3 }
def fail : Input := { stock := 2, arrival := 3, demand := 8, lost := 0 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
