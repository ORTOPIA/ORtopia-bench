import Contract

namespace Standard

-- Source: L27
-- Scope: Objective contribution for a selected route with integer revenues, integer time, time cost, and fixed cost Z. TotalProfit is the sum over the orders served on that route.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.totalProfit ∧
  0 ≤ x.timeRate ∧
  0 ≤ x.duration ∧
  0 ≤ x.fixedCost

def row (x : Input) : Prop :=
  x.contribution = x.totalProfit - x.timeRate * x.duration - x.fixedCost

def pass : Input := { totalProfit := 15, timeRate := 2, duration := 4, fixedCost := 3, contribution := 4 }
def fail : Input := { totalProfit := 15, timeRate := 2, duration := 4, fixedCost := 3, contribution := 7 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
