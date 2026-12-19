import Contract

namespace Standard

-- Source: L27
-- Scope: Velocity transition (17b) of one autonomous vehicle in one prediction step. Time and velocity are restricted to integer units; acceleration may be signed.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.speed ∧ 0 < x.step ∧ 0 ≤ x.result

def row (x : Input) : Prop :=
  x.result = x.speed + x.step * x.accel

def pass : Input := { speed := 10, step := 2, accel := -3, result := 4 }
def fail : Input := { speed := 10, step := 2, accel := -3, result := 5 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
