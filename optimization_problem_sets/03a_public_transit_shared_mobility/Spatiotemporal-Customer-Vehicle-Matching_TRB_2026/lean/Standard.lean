import Contract
import Lean.Elab.Tactic.Omega

namespace Standard

-- Source: L45
-- Scope: At a zone/time, integer-scaled demand-density derivative, arrival rate and evaluated matching outflow; the outflow represents the full common ratio in (36).
abbrev Input := Contract.Input

def domain (x : Input) : Prop := 0 ≤ x.arrival ∧ 0 ≤ x.matched

def row (x : Input) : Prop := x.slope = x.arrival - x.matched

def pass : Input := { slope := 3, arrival := 5, matched := 2 }
def fail : Input := { slope := 4, arrival := 5, matched := 2 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

theorem rearranged (x : Input) : domain x → (row x ↔ x.slope + x.matched = x.arrival) := by
  intro hd
  unfold domain at hd
  unfold row
  omega

end Standard

