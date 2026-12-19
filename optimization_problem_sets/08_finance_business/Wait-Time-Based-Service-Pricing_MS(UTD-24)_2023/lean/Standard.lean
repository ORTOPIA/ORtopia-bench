import Contract
import Lean.Elab.Tactic.Omega

namespace Standard

-- Source: L49
-- Scope: Join-at-equality threshold (6) for integer gross utility, total service payment and waiting cost at the chosen duration.
abbrev Input := Contract.Input

def domain (x : Input) : Prop := 0 ≤ x.utility ∧ 0 ≤ x.payment ∧ 0 ≤ x.waiting

def row (x : Input) : Prop := 0 ≤ x.utility - x.payment - x.waiting

def pass : Input := { utility := 6, payment := 2, waiting := 4 }
def fail : Input := { utility := 5, payment := 2, waiting := 4 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

theorem margin_form (x : Input) : row x ↔ (x.payment + x.waiting ≤ x.utility) := by
  unfold row
  omega

end Standard
