import Contract

-- P0210
-- Source: L33
-- Scope: First contingency balance with failed generator one fixed at zero, remaining generation and nonnegative unmet demand measured in quarters of system demand. Residual generator capacity is 1/4.

namespace Standard

abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  x.secondQuarterUnits ≤ 4 ∧ x.thirdQuarterUnits ≤ 1

def row (x : Input) : Prop :=
  x.secondQuarterUnits + x.thirdQuarterUnits + x.shedQuarterUnits = 4

def pass : Input :=
  { secondQuarterUnits := 2, thirdQuarterUnits := 1, shedQuarterUnits := 1 }

def fail : Input :=
  { secondQuarterUnits := 2, thirdQuarterUnits := 1, shedQuarterUnits := 0 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
