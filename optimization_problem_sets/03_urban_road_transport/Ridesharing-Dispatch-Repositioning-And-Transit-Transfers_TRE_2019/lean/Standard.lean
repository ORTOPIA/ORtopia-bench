import Contract

namespace Standard

-- Source: L29
-- Scope: Ordering of adjacent idle-vehicle positions at one repositioning node (5). Both occupancy values in the continuous relaxation (14) are represented by rational numerators with a common positive denominator.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 < x.denom ∧ 0 ≤ x.prevSlot ∧ x.prevSlot ≤ x.denom ∧ 0 ≤ x.currSlot ∧ x.currSlot ≤ x.denom

def row (x : Input) : Prop :=
  x.currSlot ≤ x.prevSlot

def pass : Input := { prevSlot := 3, currSlot := 2, denom := 4 }
def fail : Input := { prevSlot := 2, currSlot := 3, denom := 4 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
