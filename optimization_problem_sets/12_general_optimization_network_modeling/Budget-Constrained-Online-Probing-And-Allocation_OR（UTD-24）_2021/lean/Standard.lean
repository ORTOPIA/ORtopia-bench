import Contract

namespace Standard

-- Source: L12
-- Scope: Acceptance resource budget with one type and one revealed outcome. Direct and post-probe acceptance volumes use a shared positive integer denominator.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.afterProbe ∧
  0 ≤ x.direct ∧
  0 < x.unitDen ∧
  0 ≤ x.budget

def row (x : Input) : Prop :=
  x.afterProbe + x.direct ≤ x.budget * x.unitDen

def pass : Input := { afterProbe := 1, direct := 2, unitDen := 3, budget := 1 }
def fail : Input := { afterProbe := 2, direct := 2, unitDen := 3, budget := 1 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
