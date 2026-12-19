import Contract

namespace Standard

-- Source: L20
-- Scope: One lost-sales inventory transition. Delivered quantity is the evaluated supply function for the order due now and the current supply shock. Beginning stock, delivery, demand and next stock use common nonnegative units.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.opening ∧ 0 ≤ x.delivered ∧ 0 ≤ x.demand ∧ 0 ≤ x.closing

def row (x : Input) : Prop :=
  x.closing = max 0 (x.opening + x.delivered - x.demand)

def pass : Input := { opening := 3, delivered := 2, demand := 7, closing := 0 }
def fail : Input := { opening := 3, delivered := 2, demand := 7, closing := 2 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
