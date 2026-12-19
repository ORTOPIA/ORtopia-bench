import Contract

-- P0206
-- Source: L68
-- Scope: Berth start at a noninitial spatial cell (10): a rising edge in consecutive binary occupation indicators forces the berth-start indicator. Rearranged using addition.

namespace Standard

abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  x.previouslyOccupied ≤ 1 ∧ x.occupied ≤ 1 ∧ x.startsHere ≤ 1

def row (x : Input) : Prop :=
  x.occupied ≤ x.startsHere + x.previouslyOccupied

def pass : Input :=
  { previouslyOccupied := 0, occupied := 1, startsHere := 1 }

def fail : Input :=
  { previouslyOccupied := 0, occupied := 1, startsHere := 0 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
