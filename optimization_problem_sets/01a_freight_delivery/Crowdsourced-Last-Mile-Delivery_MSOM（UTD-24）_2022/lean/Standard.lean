import Contract

-- P0004
-- Source: L43
-- Scope: Utilization bound (14d) for an integer load factor R and rational P and epsilon on a common grid. Probability and safety-margin endpoints follow (14f) and the parameter definition.

namespace Standard

abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 < x.probability ∧ x.probability ≤ x.scale ∧ 0 < x.margin ∧ x.margin < x.scale

def row (x : Input) : Prop :=
  x.load * x.probability + x.margin ≤ x.scale

def pass : Input :=
  { load := 2, probability := 4, margin := 2, scale := 10 }

def fail : Input :=
  { load := 2, probability := 5, margin := 2, scale := 10 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
