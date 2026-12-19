import Contract

namespace Standard

-- Source: L12
-- Scope: Expected sales target under a fixed supplier response. Partition the shock law into two equiprobable events. The two reported conditional mean sales already account for the cap at production and use a common unit with the sales target.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.meanA ∧ x.meanA ≤ x.quantity ∧ 0 ≤ x.meanB ∧ x.meanB ≤ x.quantity ∧ 0 ≤ x.target

def row (x : Input) : Prop :=
  x.meanA + x.meanB ≥ 2 * x.target

def pass : Input := { quantity := 6, meanA := 3, meanB := 5, target := 4 }
def fail : Input := { quantity := 6, meanA := 3, meanB := 5, target := 5 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
