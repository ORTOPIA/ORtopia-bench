import Contract

-- P0460
-- Source: L29
-- Scope: One arc-time capacity row for exactly two contributing destination-deadline classes. Remaining classes contribute zero; shipments are nonnegative integers.

namespace Standard

abbrev Input := Contract.Input

def domain (_ : Input) : Prop :=
  True

def row (x : Input) : Prop :=
  x.classA + x.classB ≤ x.capacity

def pass : Input :=
  { classA := 2, classB := 4, capacity := 6 }

def fail : Input :=
  { classA := 2, classB := 4, capacity := 5 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
