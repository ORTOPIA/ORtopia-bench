import Contract

namespace Standard

-- Source: L10
-- Scope: Chance constraint on technical intervention opportunities. In a finite equiprobable scenario sample, successes count scenarios whose TIO residual is nonpositive. The required probability is supplied as a rational fraction.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 < x.scenarios ∧ 0 ≤ x.successes ∧ x.successes ≤ x.scenarios ∧ 0 < x.thresholdDen ∧ 0 ≤ x.thresholdNum ∧ x.thresholdNum ≤ x.thresholdDen

def row (x : Input) : Prop :=
  x.successes * x.thresholdDen ≥ x.thresholdNum * x.scenarios

def pass : Input := { successes := 3, scenarios := 4, thresholdNum := 3, thresholdDen := 4 }
def fail : Input := { successes := 2, scenarios := 4, thresholdNum := 3, thresholdDen := 4 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
