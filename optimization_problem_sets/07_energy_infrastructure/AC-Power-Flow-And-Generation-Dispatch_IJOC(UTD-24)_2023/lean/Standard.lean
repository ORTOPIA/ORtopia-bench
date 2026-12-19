import Contract

-- P0176
-- Source: L24
-- Scope: One branch apparent-power limit. Active and reactive flows may have either sign in the integer grid, with a nonnegative thermal rating.

namespace Standard

abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.rating

def row (x : Input) : Prop :=
  x.activePower ^ 2 + x.reactivePower ^ 2 ≤ x.rating ^ 2

def pass : Input :=
  { activePower := -3, reactivePower := 4, rating := 5 }

def fail : Input :=
  { activePower := -3, reactivePower := 5, rating := 5 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
