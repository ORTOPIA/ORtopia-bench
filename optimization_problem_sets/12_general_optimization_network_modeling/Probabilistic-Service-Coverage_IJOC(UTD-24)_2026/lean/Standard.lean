import Contract

-- P0432
-- Source: L31
-- Scope: Two-scenario probability threshold (3). Scenario probabilities and epsilon use numerators over the same positive denominator; satisfaction indicators are binary.

namespace Standard

abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  x.metA ≤ 1 ∧ x.metB ≤ 1 ∧ 0 < x.scale ∧ x.massA + x.massB = x.scale ∧ x.epsilon < x.scale

def row (x : Input) : Prop :=
  x.scale ≤ x.massA * x.metA + x.massB * x.metB + x.epsilon

def pass : Input :=
  { massA := 7, massB := 3, epsilon := 3, scale := 10, metA := 1, metB := 0 }

def fail : Input :=
  { massA := 7, massB := 3, epsilon := 2, scale := 10, metA := 1, metB := 0 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
