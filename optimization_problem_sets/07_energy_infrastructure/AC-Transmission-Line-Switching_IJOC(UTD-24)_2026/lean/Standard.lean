import Contract

namespace Standard

-- Source: L38
-- Scope: Angle difference for one directed AC arc, in signed integer angle units.
abbrev Input := Contract.Input

def domain (_ : Input) : Prop :=
  True

def row (x : Input) : Prop :=
  x.difference = x.angleI - x.angleJ

def pass : Input := { angleI := 1, angleJ := 4, difference := -3 }
def fail : Input := { angleI := 1, angleJ := 4, difference := 3 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
