import Contract

namespace Standard

-- Source: L20
-- Scope: Budget (13) in a deterministic procurement scenario, with constant integer market forecast, wholesale price, lambda, xi and budget. Multiply by positive 2*xi to clear the denominator of the positive part.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.price ∧
  0 ≤ x.forecast ∧
  0 ≤ x.markup ∧
  0 < x.xi ∧
  0 ≤ x.budget

def row (x : Input) : Prop :=
  x.price * max (x.forecast - x.price * (1+x.markup)) 0 ≤ 2 * x.xi * x.budget

def pass : Input := { price := 2, forecast := 8, markup := 1, xi := 1, budget := 4 }
def fail : Input := { price := 2, forecast := 8, markup := 1, xi := 1, budget := 3 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
