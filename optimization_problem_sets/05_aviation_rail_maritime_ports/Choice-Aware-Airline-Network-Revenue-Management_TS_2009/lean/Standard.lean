import Contract

namespace Standard

-- Scope: One Bellman inequality for one leg and one offered class consuming one seat; inventory is positive, arrival and conditional purchase probabilities are one. Interior-period affine coefficients are signed integers.
-- Source: L17
abbrev Input := Contract.Input

def domain (v : Input) : Prop :=
  1 ≤ v.inventory ∧ 0 ≤ v.fare

def row (v : Input) : Prop :=
  v.offsetNow - v.offsetNext + v.slopeNow * v.inventory - v.slopeNext * (v.inventory - 1) ≥ v.fare

def pass : Input := ⟨2, 8, 1, 1, 6, 4⟩
def fail : Input := ⟨2, 9, 1, 1, 6, 4⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

end Standard
