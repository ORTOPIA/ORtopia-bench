import Contract

namespace Standard

-- Source: L11
-- Scope: Market clearing (11) for one product coordinate, two manufacturers and two retailers, with nonnegative quantities in integer units. This checks the balance inside the manufacturer MPEC.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.makeA ∧ 0 ≤ x.makeB ∧ 0 ≤ x.retailA ∧ 0 ≤ x.retailB

def row (x : Input) : Prop :=
  x.makeA + x.makeB = x.retailA + x.retailB

def pass : Input := { makeA := 2, makeB := 5, retailA := 4, retailB := 3 }
def fail : Input := { makeA := 2, makeB := 5, retailA := 3, retailB := 3 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
