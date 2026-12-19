import Contract

namespace Standard

-- Source: L64
-- Scope: Resource equality (25b) for two allocations with integer coefficients, allocations and target. Signed coefficients and target are permitted.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.unitsA ∧
  0 ≤ x.unitsB

def row (x : Input) : Prop :=
  x.costA * x.unitsA + x.costB * x.unitsB = x.target

def pass : Input := { costA := 2, unitsA := 4, costB := -3, unitsB := 1, target := 5 }
def fail : Input := { costA := 2, unitsA := 4, costB := -3, unitsB := 1, target := 6 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
