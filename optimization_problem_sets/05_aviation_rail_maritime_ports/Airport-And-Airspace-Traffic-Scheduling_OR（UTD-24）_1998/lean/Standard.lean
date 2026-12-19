import Contract

namespace Standard

-- Source: L51
-- Scope: Sector traversal timing (5): downstream cumulative arrival at the shifted time t+l cannot precede the upstream cumulative arrival at t. Inputs are those two indexed binary values.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  (x.upstreamNow = 0 ∨ x.upstreamNow = 1) ∧
  (x.downstreamShifted = 0 ∨ x.downstreamShifted = 1)

def row (x : Input) : Prop :=
  x.downstreamShifted ≤ x.upstreamNow

def pass : Input := { upstreamNow := 1, downstreamShifted := 0 }
def fail : Input := { upstreamNow := 0, downstreamShifted := 1 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
