import Contract

-- P0069
-- Source: L36
-- Scope: One generator ramp-up inequality, with nonnegative integer power levels and rates. The online flag is from the previous period and the startup flag from the current period.

namespace Standard

abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  x.previousOn ≤ 1 ∧ x.started ≤ 1

def row (x : Input) : Prop :=
  x.current ≤ x.previous + x.ramp * x.previousOn + x.startupRamp * x.started

def pass : Input :=
  { current := 6, previous := 4, ramp := 2, startupRamp := 5, previousOn := 1, started := 0 }

def fail : Input :=
  { current := 7, previous := 4, ramp := 2, startupRamp := 5, previousOn := 1, started := 0 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
