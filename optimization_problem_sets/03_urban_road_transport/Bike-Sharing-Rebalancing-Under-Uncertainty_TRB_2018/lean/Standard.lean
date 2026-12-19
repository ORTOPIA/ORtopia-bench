import Contract

namespace Standard

-- Scope: Rebalancing bike balance at one node and scenario. Aggregate integral outbound and inbound flows; q is signed and shortfall/excess are nonnegative integers.
-- Source: L50
abbrev Input := Contract.Input

def domain (v : Input) : Prop :=
  0 ≤ v.outbound ∧ 0 ≤ v.inbound ∧ 0 ≤ v.shortage ∧ 0 ≤ v.excess

def row (v : Input) : Prop :=
  v.outbound - v.inbound = v.netDemand + v.shortage - v.excess

def pass : Input := ⟨1, 4, -3, 0, 0⟩
def fail : Input := ⟨1, 4, -3, 1, 0⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

/-- Alternative formulation. Sum incoming bikes and target withdrawals on one side, outgoing bikes and excess on the other. -/
theorem alternative_iff (v : Input) (h : domain v) :
    row v ↔ (v.outbound + v.excess = v.inbound + v.netDemand + v.shortage) := by
  unfold domain at h
  unfold row
  omega

end Standard
