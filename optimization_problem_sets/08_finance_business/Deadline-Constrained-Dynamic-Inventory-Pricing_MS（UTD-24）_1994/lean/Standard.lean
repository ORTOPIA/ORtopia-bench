import Contract

-- P0445
-- Source: L14
-- Scope: Pathwise inventory bound at a fixed horizon. Sales on one counting-process path are aggregated over two disjoint consecutive intervals up to t. No probability law is represented by this local bound.

namespace Standard

abbrev Input := Contract.Input

def domain (_ : Input) : Prop :=
  True

def row (x : Input) : Prop :=
  x.salesFirst + x.salesSecond ≤ x.inventory

def pass : Input :=
  { salesFirst := 2, salesSecond := 1, inventory := 3 }

def fail : Input :=
  { salesFirst := 2, salesSecond := 2, inventory := 3 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
