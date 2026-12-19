import Contract

-- P0322
-- Source: L35
-- Scope: Commodity-wide shortage (5) across two demand centers on an integer quantity grid. Natural subtraction implements max(total demand minus supply, 0).

namespace Standard

abbrev Input := Contract.Input

def domain (_ : Input) : Prop :=
  True

def row (x : Input) : Prop :=
  x.shortA + x.shortB = x.demandA + x.demandB - x.supply

def pass : Input :=
  { demandA := 3, demandB := 4, supply := 5, shortA := 1, shortB := 1 }

def fail : Input :=
  { demandA := 3, demandB := 4, supply := 5, shortA := 1, shortB := 0 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
