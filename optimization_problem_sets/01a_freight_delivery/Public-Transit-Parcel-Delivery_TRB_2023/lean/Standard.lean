import Contract

namespace Standard

-- Source: L19
-- Scope: Opening budget with one candidate stop, line and fleet. Costs and budget are nonnegative integers and all three activation decisions are binary.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.stopCost ∧
  0 ≤ x.lineCost ∧
  0 ≤ x.fleetCost ∧
  (x.openStop = 0 ∨ x.openStop = 1) ∧
  (x.openLine = 0 ∨ x.openLine = 1) ∧
  (x.openFleet = 0 ∨ x.openFleet = 1) ∧
  0 ≤ x.budget

def row (x : Input) : Prop :=
  x.stopCost * x.openStop + x.lineCost * x.openLine + x.fleetCost * x.openFleet ≤ x.budget

def pass : Input := { stopCost := 2, lineCost := 3, fleetCost := 5, openStop := 1, openLine := 0, openFleet := 1, budget := 7 }
def fail : Input := { stopCost := 2, lineCost := 3, fleetCost := 5, openStop := 1, openLine := 0, openFleet := 1, budget := 6 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
