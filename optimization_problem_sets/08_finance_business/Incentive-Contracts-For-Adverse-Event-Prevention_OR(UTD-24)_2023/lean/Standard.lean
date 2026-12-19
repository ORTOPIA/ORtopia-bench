import Contract
import Lean.Elab.Tactic.Omega

namespace Standard

-- Source: L22
-- Scope: One agent’s diagonal utility loss must cover its incentive threshold times traffic share, at integer-valued shares and rates.
abbrev Input := Contract.Input

def domain (x : Input) : Prop := 0 ≤ x.share ∧ x.share ≤ 1 ∧ 0 < x.beta

def row (x : Input) : Prop := x.beta * x.share ≤ x.loss

def pass : Input := { share := 1, loss := 3, beta := 3 }
def fail : Input := { share := 1, loss := 2, beta := 3 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

theorem margin_form (x : Input) : row x ↔ (0 ≤ x.loss - x.beta * x.share) := by
  unfold row
  omega

end Standard
