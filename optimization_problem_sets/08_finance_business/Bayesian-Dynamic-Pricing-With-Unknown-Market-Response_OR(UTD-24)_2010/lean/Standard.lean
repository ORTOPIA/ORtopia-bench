import Contract

namespace Standard

-- Source: L44
-- Scope: Remaining inventory at or before stockout with unit purchases, in integer stock units. The count includes purchases up through the current time.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.purchases ∧ x.purchases ≤ x.initial ∧ 0 ≤ x.remaining

def row (x : Input) : Prop :=
  x.remaining = x.initial - x.purchases

def pass : Input := { initial := 7, purchases := 3, remaining := 4 }
def fail : Input := { initial := 7, purchases := 3, remaining := 5 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
