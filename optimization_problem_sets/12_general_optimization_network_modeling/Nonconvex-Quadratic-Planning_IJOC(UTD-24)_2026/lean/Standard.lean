import Contract

-- P0197
-- Source: L64
-- Scope: A lifted base inequality (L64–67) with n=2, zero linear and diagonal coefficients, and one signed integer off-diagonal coefficient. Lifted entry and RHS lie on a common rational grid; retain the factor two.

namespace Standard

abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 < x.scale ∧ 0 ≤ x.liftedNum ∧ x.liftedNum ≤ x.scale

def row (x : Input) : Prop :=
  2 * x.crossCoeff * x.liftedNum ≤ x.boundNum

def pass : Input :=
  { crossCoeff := 3, liftedNum := 1, boundNum := 6, scale := 4 }

def fail : Input :=
  { crossCoeff := 3, liftedNum := 1, boundNum := 5, scale := 4 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
