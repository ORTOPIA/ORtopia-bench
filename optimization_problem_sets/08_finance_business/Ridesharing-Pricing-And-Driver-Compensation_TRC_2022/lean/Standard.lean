import Contract

namespace Standard

-- Scope: Bellman row specialized to a deterministic action and successor, with fixed discount 0.97 and signed integral reward and values.
-- Source: L42
abbrev Input := Contract.Input

def domain (_ : Input) : Prop :=
  True

def row (v : Input) : Prop :=
  100 * v.value = 100 * v.reward + 97 * v.nextValue

def pass : Input := ⟨102, 5, 100⟩
def fail : Input := ⟨105, 5, 100⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

/-- Alternative formulation. The signed change relative to immediate reward is 97 percent of future value. -/
theorem alternative_iff (v : Input) (h : domain v) :
    row v ↔ (100 * (v.value - v.reward) = 97 * v.nextValue) := by
  unfold domain at h
  unfold row
  omega

end Standard
