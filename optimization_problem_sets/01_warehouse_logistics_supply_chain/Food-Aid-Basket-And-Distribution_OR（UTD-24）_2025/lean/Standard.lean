import Contract

namespace Standard

-- Scope: A single nutrient requirement with two foods, using whole-number nutrient coefficients, basket amounts and requirement.
-- Source: L62
abbrev Input := Contract.Input

def domain (_ : Input) : Prop :=
  True

def row (v : Input) : Prop :=
  v.nutrientA * v.amountA + v.nutrientB * v.amountB ≥ v.need

def pass : Input := ⟨2, 3, 1, 4, 10⟩
def fail : Input := ⟨2, 3, 1, 4, 11⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

end Standard
