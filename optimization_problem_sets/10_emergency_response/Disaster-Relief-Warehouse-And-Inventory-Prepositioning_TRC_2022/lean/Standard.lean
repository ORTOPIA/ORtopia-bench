import Contract

namespace Standard

-- Source: L28
-- Scope: Warehouse opening and inventory capacity at one location and two relief item types. Quantity, unit sizes and capacity use integer values.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  (x.openSite = 0 ∨ x.openSite = 1) ∧
  0 < x.sizeA ∧
  0 ≤ x.amountA ∧
  0 < x.sizeB ∧
  0 ≤ x.amountB ∧
  0 ≤ x.capacity

def row (x : Input) : Prop :=
  x.sizeA * x.amountA + x.sizeB * x.amountB ≤ x.capacity * x.openSite

def pass : Input := { openSite := 1, sizeA := 2, amountA := 3, sizeB := 1, amountB := 2, capacity := 8 }
def fail : Input := { openSite := 0, sizeA := 2, amountA := 3, sizeB := 1, amountB := 2, capacity := 8 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
