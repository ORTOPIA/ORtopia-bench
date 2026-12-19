import Contract

-- P0063
-- Source: L41
-- Scope: Hub capacity for two origins and one candidate hub. Integer outbound demand and capacity, binary assignments and opening.

namespace Standard

abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  x.assignA ≤ 1 ∧ x.assignB ≤ 1 ∧ x.opened ≤ 1

def row (x : Input) : Prop :=
  x.volumeA * x.assignA + x.volumeB * x.assignB ≤ x.capacity * x.opened

def pass : Input :=
  { volumeA := 3, volumeB := 2, assignA := 1, assignB := 1, capacity := 5, opened := 1 }

def fail : Input :=
  { volumeA := 3, volumeB := 2, assignA := 1, assignB := 1, capacity := 4, opened := 1 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
