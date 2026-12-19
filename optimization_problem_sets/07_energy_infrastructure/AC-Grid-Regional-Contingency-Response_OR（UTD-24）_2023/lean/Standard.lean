import Contract

-- P0439
-- Source: L22
-- Scope: One equality residual component in one contingency state. Signed integral residual denotes the evaluated component of b; its positive and negative relaxation variables are nonnegative.

namespace Standard

abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.slackPlus ∧ 0 ≤ x.slackMinus

def row (x : Input) : Prop :=
  x.residual = x.slackPlus - x.slackMinus

def pass : Input :=
  { residual := -3, slackPlus := 1, slackMinus := 4 }

def fail : Input :=
  { residual := -3, slackPlus := 4, slackMinus := 1 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
