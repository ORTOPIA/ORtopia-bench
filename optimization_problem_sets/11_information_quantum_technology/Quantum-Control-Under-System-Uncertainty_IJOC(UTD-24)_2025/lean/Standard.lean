import Contract

-- P0056
-- Source: L19
-- Scope: Control penalty M1 with a single time step and two controls on a shared rational grid. The reported penalty has denominator grid squared.

namespace Standard

abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 < x.grid ∧ 0 ≤ x.controlA ∧ x.controlA ≤ x.grid ∧ 0 ≤ x.controlB ∧ x.controlB ≤ x.grid ∧ 0 ≤ x.penaltyNumerator

def row (x : Input) : Prop :=
  x.penaltyNumerator = (x.controlA + x.controlB - x.grid) ^ 2

def pass : Input :=
  { controlA := 1, controlB := 2, grid := 4, penaltyNumerator := 1 }

def fail : Input :=
  { controlA := 1, controlB := 2, grid := 4, penaltyNumerator := 0 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
