import Contract

-- P0215
-- Source: L26
-- Scope: Port-period capacity constraint L26–28 with two contributing train allocations and all other terms zero. Each unit carries the common train tonnage; integral tonnage and train-count slice.

namespace Standard

abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 < x.trainTonnage

def row (x : Input) : Prop :=
  x.trainTonnage * (x.allocationA + x.allocationB) ≤ x.portCapacity

def pass : Input :=
  { trainTonnage := 4, allocationA := 1, allocationB := 2, portCapacity := 12 }

def fail : Input :=
  { trainTonnage := 4, allocationA := 1, allocationB := 2, portCapacity := 11 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
