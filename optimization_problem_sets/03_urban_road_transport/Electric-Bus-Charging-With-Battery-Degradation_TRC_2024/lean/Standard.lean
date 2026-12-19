import Contract

namespace Standard

-- Source: L26
-- Scope: Conditional state-of-charge balance on one bus connection. Inputs are an integer slice of energy, charging rate and time, retaining the binary connection and both Big-M bounds.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.sucEnergy ∧
  0 ≤ x.prevEnergy ∧
  0 ≤ x.rate ∧
  0 ≤ x.duration ∧
  (x.active = 0 ∨ x.active = 1) ∧
  0 ≤ x.consumption ∧
  0 < x.bigM

def row (x : Input) : Prop :=
  -(x.bigM * (1-x.active)) ≤ x.sucEnergy - x.prevEnergy - x.rate * x.duration + x.active * x.consumption ∧ x.sucEnergy - x.prevEnergy - x.rate * x.duration + x.active * x.consumption ≤ x.bigM * (1-x.active)

def pass : Input := { sucEnergy := 9, prevEnergy := 7, rate := 2, duration := 3, active := 1, consumption := 4, bigM := 30 }
def fail : Input := { sucEnergy := 10, prevEnergy := 7, rate := 2, duration := 3, active := 1, consumption := 4, bigM := 30 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
