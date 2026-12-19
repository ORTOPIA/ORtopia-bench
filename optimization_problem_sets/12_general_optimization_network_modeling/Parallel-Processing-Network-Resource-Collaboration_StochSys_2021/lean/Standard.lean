import Contract
import Lean.Elab.Tactic.Omega

namespace Standard

-- Source: L16
-- Scope: One resource at one observation time; service aggregates all simultaneously required uses of that resource in common integer time units.
abbrev Input := Contract.Input

def domain (x : Input) : Prop := 0 ≤ x.idle ∧ 0 ≤ x.busy ∧ 0 ≤ x.clock

def row (x : Input) : Prop := x.idle = x.clock - x.busy

def pass : Input := { idle := 1, clock := 4, busy := 3 }
def fail : Input := { idle := 0, clock := 4, busy := 3 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

theorem rearranged (x : Input) : domain x → (row x ↔ x.idle + x.busy = x.clock) := by
  intro hd
  unfold domain at hd
  unfold row
  omega

end Standard

