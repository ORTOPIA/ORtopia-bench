import Contract

-- P0094
-- Source: L33
-- Scope: Unloading duration for a two-customer trip. Nonnegative integral quantities, time per unit and endpoints of the reserved contiguous block of slots.

namespace Standard

abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  x.slotStart < x.slotEnd ∧ 0 < x.timePerUnit

def row (x : Input) : Prop :=
  x.slotStart + x.timePerUnit * (x.quantityA + x.quantityB) ≤ x.slotEnd

def pass : Input :=
  { quantityA := 1, quantityB := 2, timePerUnit := 2, slotStart := 3, slotEnd := 9 }

def fail : Input :=
  { quantityA := 1, quantityB := 2, timePerUnit := 2, slotStart := 3, slotEnd := 8 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
