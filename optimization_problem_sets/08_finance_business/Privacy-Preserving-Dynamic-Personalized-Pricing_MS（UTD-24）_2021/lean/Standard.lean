import Contract

namespace Standard

-- Source: L159
-- Scope: Unperturbed covariance-tree update for a scalar feature u/d at a single update before clearing lower nodes. Two accumulated sums are in units of 1/d². Noise and the published release are separate stages.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 < x.denom ∧ -x.denom ≤ x.feature ∧ x.feature ≤ x.denom ∧ 0 ≤ x.lowerSum ∧ 0 ≤ x.updated

def row (x : Input) : Prop :=
  x.updated = x.feature * x.feature + x.lowerSum

def pass : Input := { feature := 3, denom := 4, lowerSum := 7, updated := 16 }
def fail : Input := { feature := 3, denom := 4, lowerSum := 7, updated := 10 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
