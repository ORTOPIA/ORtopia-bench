import Contract

-- P0034
-- Source: L157
-- Scope: DC branch power flow at one oriented line. Angle, flow and susceptance are sampled on the signed integer lattice.

namespace Standard

abbrev Input := Contract.Input

def domain (_ : Input) : Prop :=
  True

def row (x : Input) : Prop :=
  x.power = x.susceptance * (x.originAngle - x.destinationAngle)

def pass : Input :=
  { susceptance := 2, originAngle := 1, destinationAngle := 3, power := -4 }

def fail : Input :=
  { susceptance := 2, originAngle := 1, destinationAngle := 3, power := 4 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
