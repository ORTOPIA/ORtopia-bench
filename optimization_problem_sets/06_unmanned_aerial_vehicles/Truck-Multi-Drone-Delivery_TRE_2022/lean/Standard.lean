import Contract

-- P0191
-- Source: L50
-- Scope: At two successive truck positions the terminal cannot be left after it has been reached. The two y indicators are binary.

namespace Standard

abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  x.atTerminalNow ≤ 1 ∧ x.atTerminalNext ≤ 1

def row (x : Input) : Prop :=
  x.atTerminalNow ≤ x.atTerminalNext

def pass : Input :=
  { atTerminalNow := 0, atTerminalNext := 1 }

def fail : Input :=
  { atTerminalNow := 1, atTerminalNext := 0 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
