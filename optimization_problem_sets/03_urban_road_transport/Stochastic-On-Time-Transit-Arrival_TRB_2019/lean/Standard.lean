import Contract
import Lean.Elab.Tactic.Omega

namespace Standard

-- Source: L20
-- Scope: Integer-minute slice of the reachable time domain at a station: remaining budget and elapsed wait are both nonnegative.
abbrev Input := Contract.Input

def domain (x : Input) : Prop := 0 ≤ x.elapsed ∧ 0 ≤ x.remaining ∧ 0 ≤ x.deadline

def row (x : Input) : Prop := x.elapsed ≤ x.deadline ∧ x.remaining ≤ x.deadline - x.elapsed

def pass : Input := { elapsed := 2, remaining := 3, deadline := 5 }
def fail : Input := { elapsed := 2, remaining := 4, deadline := 5 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

theorem rearranged (x : Input) : domain x → (row x ↔ x.elapsed + x.remaining ≤ x.deadline) := by
  intro hd
  unfold domain at hd
  unfold row
  omega

end Standard

