import Contract

namespace Standard

-- Source: L54
-- Scope: Onboard passenger count immediately after one scheduled stop. With unit passenger increments, pickup flag one adds one and delivery flag zero removes one. Counts are nonnegative.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.before ∧ 0 ≤ x.afterStop ∧ (x.pickup = 0 ∨ x.pickup = 1)

def row (x : Input) : Prop :=
  x.afterStop = x.before + 2 * x.pickup - 1

def pass : Input := { before := 5, pickup := 0, afterStop := 4 }
def fail : Input := { before := 5, pickup := 0, afterStop := 6 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
