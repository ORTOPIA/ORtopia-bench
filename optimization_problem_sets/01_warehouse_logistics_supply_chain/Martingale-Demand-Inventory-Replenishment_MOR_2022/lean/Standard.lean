import Contract

-- P0457
-- Source: L68
-- Scope: Single-period holding and backlog cost on the integer slice. Natural subtraction computes the two positive parts and the holding coefficient is one.

namespace Standard

abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 < x.backlogCost

def row (x : Input) : Prop :=
  x.reported = x.backlogCost * (x.demand - x.stock) + (x.stock - x.demand)

def pass : Input :=
  { stock := 2, demand := 5, backlogCost := 3, reported := 9 }

def fail : Input :=
  { stock := 2, demand := 5, backlogCost := 3, reported := 3 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
