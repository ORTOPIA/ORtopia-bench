import Contract

namespace Standard

-- Source: L55
-- Scope: Edge linking for one origin-destination pair. Flow is represented by a numerator over a positive denominator so the complete rational unit interval is represented; upgrade is binary.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.flowNum ∧
  0 < x.flowDen ∧
  (x.upgraded = 0 ∨ x.upgraded = 1) ∧
  x.flowNum ≤ x.flowDen

def row (x : Input) : Prop :=
  x.flowNum ≤ x.upgraded * x.flowDen

def pass : Input := { flowNum := 1, flowDen := 2, upgraded := 1 }
def fail : Input := { flowNum := 1, flowDen := 2, upgraded := 0 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
