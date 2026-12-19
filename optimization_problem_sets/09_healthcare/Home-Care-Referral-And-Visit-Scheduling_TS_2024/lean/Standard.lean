import Contract

namespace Standard

-- Source: L15
-- Scope: Discounted occupation normalization (20b). Total occupation mass and the discount use positive rational denominators; massNum already aggregates all state-action pairs.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.discountNum ∧
  0 < x.discountDen ∧
  0 ≤ x.massNum ∧
  0 < x.massDen ∧
  0 < x.discountNum ∧ x.discountNum < x.discountDen

def row (x : Input) : Prop :=
  (x.discountDen - x.discountNum) * x.massNum = x.discountDen * x.massDen

def pass : Input := { discountNum := 2, discountDen := 3, massNum := 3, massDen := 1 }
def fail : Input := { discountNum := 2, discountDen := 3, massNum := 2, massDen := 1 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
