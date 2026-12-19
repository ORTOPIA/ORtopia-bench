import Contract

-- P0442
-- Source: L24
-- Scope: One row of the future input data matrix with two columns, at one subsystem. Coefficients, trajectory weights and control use signed integer values.

namespace Standard

abbrev Input := Contract.Input

def domain (_ : Input) : Prop :=
  True

def row (x : Input) : Prop :=
  x.control = x.colA * x.coeffA + x.colB * x.coeffB

def pass : Input :=
  { colA := 2, colB := -3, coeffA := 1, coeffB := 2, control := -4 }

def fail : Input :=
  { colA := 2, colB := -3, coeffA := 1, coeffB := 2, control := 4 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
