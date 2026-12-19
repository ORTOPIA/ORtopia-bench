import Contract

-- P0020
-- Source: L78
-- Scope: One colour window with maximum run length two and three consecutive positions. Each bit is the indicator that its position has the fixed colour after summing over variants.

namespace Standard

abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  x.first ≤ 1 ∧ x.second ≤ 1 ∧ x.third ≤ 1

def row (x : Input) : Prop :=
  x.first + x.second + x.third ≤ 2

def pass : Input :=
  { first := 1, second := 0, third := 1 }

def fail : Input :=
  { first := 1, second := 1, third := 1 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
