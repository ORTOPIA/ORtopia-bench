import Contract
import Lean.Elab.Tactic.Omega

namespace Standard

-- Source: L32
-- Scope: One customer class initially empty, integer arrivals, queue population and departure counts at its two alternative servers.
abbrev Input := Contract.Input

def domain (x : Input) : Prop := 0 ≤ x.queue ∧ 0 ≤ x.arrivals ∧ 0 ≤ x.left1 ∧ 0 ≤ x.left2

def row (x : Input) : Prop := x.queue = x.arrivals - (x.left1 + x.left2)

def pass : Input := { queue := 2, arrivals := 6, left1 := 1, left2 := 3 }
def fail : Input := { queue := 3, arrivals := 6, left1 := 1, left2 := 3 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

theorem rearranged (x : Input) : domain x → (row x ↔ x.queue + x.left1 + x.left2 = x.arrivals) := by
  intro hd
  unfold domain at hd
  unfold row
  omega

end Standard

