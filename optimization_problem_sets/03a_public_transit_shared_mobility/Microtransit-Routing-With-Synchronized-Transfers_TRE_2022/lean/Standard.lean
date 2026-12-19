import Contract

-- P0112
-- Source: L47
-- Scope: Passenger travel-time constraint at one arc and request for two vehicles. Integral times with at most one binary arc assignment as in L45.

namespace Standard

abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  x.vehicleA ≤ 1 ∧ x.vehicleB ≤ 1 ∧ x.vehicleA + x.vehicleB ≤ 1 ∧ 0 < x.bigM

def row (x : Input) : Prop :=
  x.originTime + x.travel ≤ x.destinationTime + (1 - (x.vehicleA + x.vehicleB)) * x.bigM

def pass : Input :=
  { originTime := 3, destinationTime := 7, travel := 4, bigM := 10, vehicleA := 0, vehicleB := 1 }

def fail : Input :=
  { originTime := 3, destinationTime := 6, travel := 4, bigM := 10, vehicleA := 0, vehicleB := 1 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
