import Contract

-- P0052
-- Source: L40
-- Scope: Battery arrival at a noninitial leg equals the previous departure energy minus robust leg consumption. Nonnegative integral kWh, rearranged to avoid truncated subtraction.

namespace Standard

abbrev Input := Contract.Input

def domain (_ : Input) : Prop :=
  True

def row (x : Input) : Prop :=
  x.arrive + x.robustUse = x.departPrev

def pass : Input :=
  { arrive := 7, departPrev := 11, robustUse := 4 }

def fail : Input :=
  { arrive := 8, departPrev := 11, robustUse := 4 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
