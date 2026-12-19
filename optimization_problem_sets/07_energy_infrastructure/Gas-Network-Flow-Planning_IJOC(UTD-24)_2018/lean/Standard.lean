import Contract

namespace Standard

-- Source: L56
-- Scope: Signed gas-flow balance at one supply node with one incoming and one outgoing arc. Use signed integer arc flows and a nonnegative supply injection.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.injection

def row (x : Input) : Prop :=
  x.outflow - x.inflow = x.injection

def pass : Input := { outflow := 6, inflow := 2, injection := 4 }
def fail : Input := { outflow := 6, inflow := 2, injection := 3 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
