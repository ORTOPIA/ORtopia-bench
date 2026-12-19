import Contract

namespace Standard

-- Source: L46
-- Scope: Payment received under the one linear contract chosen by a reported signal. Order size and commission are nonnegative whole units, while base salary and the resulting transfer may be signed.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.order ∧ 0 ≤ x.commission

def row (x : Input) : Prop :=
  x.payment = x.commission * x.order + x.salary

def pass : Input := { order := 4, commission := 3, salary := -2, payment := 10 }
def fail : Input := { order := 4, commission := 3, salary := -2, payment := 11 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
