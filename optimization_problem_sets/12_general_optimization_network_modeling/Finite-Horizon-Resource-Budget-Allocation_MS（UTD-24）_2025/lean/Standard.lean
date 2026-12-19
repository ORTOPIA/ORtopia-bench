import Contract

namespace Standard

-- Scope: One resource budget over three periods. The three inputs are realized integral nonnegative resource consumptions at chosen actions. Other budgets and the reward functions are outside this row.
-- Source: L9
abbrev Input := Contract.Input

def domain (_ : Input) : Prop :=
  True

def row (v : Input) : Prop :=
  v.useFirst + v.useSecond + v.useThird ≤ v.budget

def pass : Input := ⟨2, 5, 3, 10⟩
def fail : Input := ⟨2, 5, 3, 9⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

/-- Alternative formulation. Check sequential residual capacity as the budget is spent. -/
theorem alternative_iff (v : Input) (h : domain v) :
    row v ↔ (v.useFirst ≤ v.budget ∧ v.useSecond ≤ v.budget - v.useFirst ∧ v.useThird ≤ v.budget - v.useFirst - v.useSecond) := by
  unfold domain at h
  unfold row
  omega

end Standard
