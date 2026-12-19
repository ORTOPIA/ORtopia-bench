import Contract

namespace Standard

-- Source: L98
-- Scope: Sale balance (22i) for one product, distribution and supply scenario, on nonnegative integer quantities.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.fullPrice ∧
  0 ≤ x.discount ∧
  0 ≤ x.inventory

def row (x : Input) : Prop :=
  x.fullPrice + x.discount = x.inventory

def pass : Input := { fullPrice := 4, discount := 3, inventory := 7 }
def fail : Input := { fullPrice := 4, discount := 3, inventory := 8 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
