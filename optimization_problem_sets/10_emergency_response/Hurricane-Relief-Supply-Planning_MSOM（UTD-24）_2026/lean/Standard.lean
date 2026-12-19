import Contract

namespace Standard

-- Source: L112
-- Scope: Child-node inventory (10b) at one facility in integer units. Dispatched is the sum of its deliveries to all demand points.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.parentStock ∧
  0 ≤ x.dispatched ∧
  0 ≤ x.produced ∧
  0 ≤ x.childStock

def row (x : Input) : Prop :=
  x.childStock = x.parentStock - x.dispatched + x.produced

def pass : Input := { parentStock := 7, dispatched := 5, produced := 4, childStock := 6 }
def fail : Input := { parentStock := 7, dispatched := 5, produced := 4, childStock := 7 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
