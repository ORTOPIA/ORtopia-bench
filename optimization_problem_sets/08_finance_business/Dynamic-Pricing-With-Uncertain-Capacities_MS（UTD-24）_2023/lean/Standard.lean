import Contract

namespace Standard

-- Source: L74
-- Scope: Nonselling firm continuation price distribution (2) after a sale, for positive posterior and a price from the posterior up to but excluding one. Posterior and price share a positive denominator; the reported CDF has its own denominator. The endpoint atom has a separate row in the source.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 < x.theta ∧ x.theta ≤ x.price ∧ x.price < x.scale ∧ 0 < x.cdfDen ∧ 0 ≤ x.cdfNum ∧ x.cdfNum ≤ x.cdfDen

def row (x : Input) : Prop :=
  x.cdfNum * x.price = x.cdfDen * (x.price - x.theta)

def pass : Input := { theta := 2, price := 6, scale := 8, cdfNum := 2, cdfDen := 3 }
def fail : Input := { theta := 2, price := 6, scale := 8, cdfNum := 1, cdfDen := 3 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
