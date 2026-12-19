import Contract

-- P0048
-- Source: L25
-- Scope: Cluster cut (10), with three crossing customer-to-customer edges, all binary. Exactly two incident crossings are used. All remaining crossing edges, including depot edges, have zero use on this slice.

namespace Standard

abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  x.crossA ≤ 1 ∧ x.crossB ≤ 1 ∧ x.crossC ≤ 1

def row (x : Input) : Prop :=
  x.crossA + x.crossB + x.crossC = 2

def pass : Input :=
  { crossA := 1, crossB := 1, crossC := 0 }

def fail : Input :=
  { crossA := 1, crossB := 1, crossC := 1 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
