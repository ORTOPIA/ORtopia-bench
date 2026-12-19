import Contract

-- P0152
-- Source: L29
-- Scope: Capacity constraint (11) for one vehicle, one noninitial trip and two passenger requests. Binary request flags and integral passenger counts.

namespace Standard

abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  x.selectedA ≤ 1 ∧ x.selectedB ≤ 1 ∧ 0 < x.sizeA ∧ 0 < x.sizeB

def row (x : Input) : Prop :=
  x.selectedA * x.sizeA + x.selectedB * x.sizeB ≤ x.capacity

def pass : Input :=
  { selectedA := 1, selectedB := 1, sizeA := 3, sizeB := 2, capacity := 5 }

def fail : Input :=
  { selectedA := 1, selectedB := 1, sizeA := 3, sizeB := 2, capacity := 4 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
