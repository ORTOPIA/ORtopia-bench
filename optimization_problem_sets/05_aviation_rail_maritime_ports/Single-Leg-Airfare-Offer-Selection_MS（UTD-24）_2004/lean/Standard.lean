import Contract

namespace Standard

-- Scope: One positive-inventory Bellman row with arrival probability one, an empty offer and a single purchasable product chosen with certainty when offered. Whole-unit fares and continuation values.
-- Source: L10
abbrev Input := Contract.Input

def domain (v : Input) : Prop :=
  0 ≤ v.lessInventory ∧ v.lessInventory ≤ v.previous

def row (v : Input) : Prop :=
  v.value = v.previous + max 0 ((v.fare : Int) - (v.previous - v.lessInventory))

def pass : Input := ⟨8, 10, 6, 14⟩
def fail : Input := ⟨8, 10, 6, 18⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

end Standard
