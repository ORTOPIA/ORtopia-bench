import Contract

namespace Standard

-- Scope: One inventory transition with replenishment to at least the prior state. Signed whole-unit ending inventory allows backlog; realized demand here is nonnegative and integral.
-- Source: L15
abbrev Input := Contract.Input

def domain (v : Input) : Prop :=
  0 ≤ v.demand

def row (v : Input) : Prop :=
  v.previous ≤ v.orderUpTo ∧ v.successor = v.orderUpTo - v.demand

def pass : Input := ⟨1, 3, 5, -2⟩
def fail : Input := ⟨1, 3, 5, 0⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

/-- Alternative formulation. The one-stage inventory change equals ordered units minus realized demand. -/
theorem alternative_iff (v : Input) (h : domain v) :
    row v ↔ (v.previous ≤ v.orderUpTo ∧ v.successor - v.previous = (v.orderUpTo - v.previous) - v.demand) := by
  unfold domain at h
  unfold row
  omega

end Standard
