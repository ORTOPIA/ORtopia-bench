import Contract

-- P0145
-- Source: L23
-- Scope: Truck payload bound for one team and two customers. A customer's demand consumes truck capacity whether delivered by truck or drone. Integral quantities and exclusive service modes.

namespace Standard

abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  x.truckA ≤ 1 ∧ x.droneA ≤ 1 ∧ x.truckB ≤ 1 ∧ x.droneB ≤ 1 ∧ x.truckA + x.droneA ≤ 1 ∧ x.truckB + x.droneB ≤ 1

def row (x : Input) : Prop :=
  x.demandA * (x.truckA + x.droneA) + x.demandB * (x.truckB + x.droneB) ≤ x.capacity

def pass : Input :=
  { demandA := 3, demandB := 4, truckA := 1, droneA := 0, truckB := 0, droneB := 1, capacity := 7 }

def fail : Input :=
  { demandA := 3, demandB := 4, truckA := 1, droneA := 0, truckB := 0, droneB := 1, capacity := 6 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
