import Contract

-- P0074
-- Source: L71
-- Scope: First second-order-cone constraint (L71–77) in scalar dimension with epsilon = 1. Alpha, w, and lambda1 use integer numerators over a common denominator. Bounds on w and lambda1 ensure a nonnegative cone right-hand side; squaring is exact.

namespace Standard

abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 < x.scale ∧ 0 ≤ x.weight ∧ x.weight ≤ x.scale ∧ 0 ≤ x.multiplier

def row (x : Input) : Prop :=
  4 * x.alpha ^ 2 + (x.scale - x.weight - x.multiplier) ^ 2 ≤ (x.scale - x.weight + x.multiplier) ^ 2

def pass : Input :=
  { alpha := 1, weight := 1, multiplier := 1, scale := 2 }

def fail : Input :=
  { alpha := 2, weight := 1, multiplier := 1, scale := 2 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
