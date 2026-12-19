import Contract

-- P0167
-- Source: L77
-- Scope: One storage state transition at a one-unit step with charge efficiency 1/2 and discharge efficiency 1/2. All energies and powers on the integer slice; multiply the energy equation by two.

namespace Standard

abbrev Input := Contract.Input

def domain (_ : Input) : Prop :=
  True

def row (x : Input) : Prop :=
  2 * x.current + 4 * x.discharging = 2 * x.previous + x.charging

def pass : Input :=
  { current := 5, previous := 7, charging := 0, discharging := 1 }

def fail : Input :=
  { current := 6, previous := 7, charging := 0, discharging := 1 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
