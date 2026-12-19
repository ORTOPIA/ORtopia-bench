import Contract

-- P0201
-- Source: L53
-- Scope: Switchable transmission line limits at one scenario-tree node. Signed integral flows, nonpositive lower and nonnegative upper ratings, binary activation.

namespace Standard

abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  x.lower ≤ 0 ∧ 0 ≤ x.upper ∧ 0 ≤ x.switched ∧ x.switched ≤ 1

def row (x : Input) : Prop :=
  x.lower * x.switched ≤ x.flow ∧ x.flow ≤ x.upper * x.switched

def pass : Input :=
  { lower := -4, upper := 6, flow := -4, switched := 1 }

def fail : Input :=
  { lower := -4, upper := 6, flow := -1, switched := 0 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
