import Contract

-- P0059
-- Source: L32
-- Scope: Matching availability for one type. Same-type matches consume two participants; crossBelow and crossAbove are totals matched to lower and higher types.

namespace Standard

abbrev Input := Contract.Input

def domain (_ : Input) : Prop :=
  True

def row (x : Input) : Prop :=
  2 * x.sameType + x.crossBelow + x.crossAbove ≤ x.available

def pass : Input :=
  { sameType := 2, crossBelow := 1, crossAbove := 2, available := 7 }

def fail : Input :=
  { sameType := 2, crossBelow := 1, crossAbove := 2, available := 6 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
