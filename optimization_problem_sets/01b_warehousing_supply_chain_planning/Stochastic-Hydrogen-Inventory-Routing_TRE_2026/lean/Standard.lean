import Contract
import Lean.Elab.Tactic.Omega

namespace Standard

-- Source: L19
-- Scope: One customer in the daily post-delivery tank-capacity constraint, with inventories and delivered quantity in integer units.
abbrev Input := Contract.Input

def domain (x : Input) : Prop := 0 ≤ x.stock ∧ 0 ≤ x.delivery ∧ x.stock ≤ x.capacity

def row (x : Input) : Prop := x.stock + x.delivery ≤ x.capacity

def pass : Input := { stock := 7, delivery := 3, capacity := 10 }
def fail : Input := { stock := 7, delivery := 4, capacity := 10 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

theorem rearranged (x : Input) : domain x → (row x ↔ x.delivery ≤ x.capacity - x.stock) := by
  intro hd
  unfold domain at hd
  unfold row
  omega

end Standard

