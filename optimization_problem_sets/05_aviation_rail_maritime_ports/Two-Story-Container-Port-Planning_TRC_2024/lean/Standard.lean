import Contract

namespace Standard

-- Source: L21
-- Scope: The two-level crane count in one scenario-period must fit both the port-wide crane pool and its period power-derived limit.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.upperLevel ∧
  0 ≤ x.lowerLevel ∧
  0 ≤ x.totalCranes ∧
  0 ≤ x.periodLimit

def row (x : Input) : Prop :=
  x.upperLevel + x.lowerLevel ≤ min x.totalCranes x.periodLimit

def pass : Input := { upperLevel := 3, lowerLevel := 4, totalCranes := 9, periodLimit := 7 }
def fail : Input := { upperLevel := 3, lowerLevel := 4, totalCranes := 9, periodLimit := 6 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
