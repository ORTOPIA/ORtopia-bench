import Contract

-- P0159
-- Source: L49
-- Scope: Power station linking (5) for one supply station and two possible charging sites. All installation and connection indicators are binary.

namespace Standard

abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  x.installed ≤ 1 ∧ x.connectedA ≤ 1 ∧ x.connectedB ≤ 1

def row (x : Input) : Prop :=
  x.installed = x.connectedA + x.connectedB

def pass : Input :=
  { installed := 1, connectedA := 0, connectedB := 1 }

def fail : Input :=
  { installed := 1, connectedA := 1, connectedB := 1 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
