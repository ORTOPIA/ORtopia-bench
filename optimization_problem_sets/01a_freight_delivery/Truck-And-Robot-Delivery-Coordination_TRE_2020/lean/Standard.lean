import Contract

namespace Standard

-- Source: L25
-- Scope: Duration of one combined truck/robot operation after computing the two path times. These are nonnegative integer durations; an empty robot path has zero duration.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.truckTime ∧
  0 ≤ x.robotTime ∧
  0 ≤ x.duration

def row (x : Input) : Prop :=
  x.duration = max x.truckTime x.robotTime

def pass : Input := { truckTime := 4, robotTime := 7, duration := 7 }
def fail : Input := { truckTime := 4, robotTime := 7, duration := 11 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
