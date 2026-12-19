import Contract

namespace Standard

-- Source: L46
-- Scope: Conditional battery update (6) at one vehicle arc, with nonnegative integer energy quantities and binary arc use.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  (x.active = 0 ∨ x.active = 1) ∧
  0 ≤ x.originCharge ∧
  0 ≤ x.consumed ∧
  0 ≤ x.added ∧
  0 ≤ x.destCharge

def row (x : Input) : Prop :=
  x.active = 1 → x.destCharge = x.originCharge - x.consumed + x.added

def pass : Input := { active := 1, originCharge := 7, consumed := 4, added := 2, destCharge := 5 }
def fail : Input := { active := 1, originCharge := 7, consumed := 4, added := 2, destCharge := 6 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
