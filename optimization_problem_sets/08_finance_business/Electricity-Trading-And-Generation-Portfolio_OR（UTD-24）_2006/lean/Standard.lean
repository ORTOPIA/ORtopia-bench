import Contract

namespace Standard

-- Scope: Electricity demand balance for one period and segment, with signed integral net forward holdings, spot purchase, generation and demand; restrict the latter two to nonnegative values.
-- Source: L131
abbrev Input := Contract.Input

def domain (v : Input) : Prop :=
  0 ≤ v.generated ∧ 0 ≤ v.demand

def row (v : Input) : Prop :=
  v.netHoldings + v.spot + v.generated = v.demand

def pass : Input := ⟨-2, 3, 6, 7⟩
def fail : Input := ⟨-2, 3, 6, 6⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

/-- Alternative formulation. Compute the signed spot trade as the residual demand after generation and forwards. -/
theorem alternative_iff (v : Input) (h : domain v) :
    row v ↔ (v.spot = v.demand - v.generated - v.netHoldings) := by
  unfold domain at h
  unfold row
  omega

end Standard
