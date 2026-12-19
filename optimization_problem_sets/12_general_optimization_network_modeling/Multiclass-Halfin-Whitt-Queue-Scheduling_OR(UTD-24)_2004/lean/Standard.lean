import Contract
import Lean.Elab.Tactic.Omega

namespace Standard

-- Source: L20
-- Scope: Two-class integer specialization of the diffusion scheduling action constraints (17).
abbrev Input := Contract.Input

def domain (_x : Input) : Prop := True

def row (x : Input) : Prop := x.u₁ ≤ x.x₁ ∧ x.u₂ ≤ x.x₂ ∧ x.u₁ + x.u₂ = min (x.x₁ + x.x₂) 0

def pass : Input := { x₁ := 3, x₂ := (-1), u₁ := 1, u₂ := (-1) }
def fail : Input := { x₁ := 3, x₂ := (-1), u₁ := 2, u₂ := (-1) }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

theorem margin_form (x : Input) : row x ↔ (0 ≤ x.x₁ - x.u₁ ∧ 0 ≤ x.x₂ - x.u₂ ∧ x.u₁ + x.u₂ = min (x.x₁ + x.x₂) 0) := by
  unfold row
  omega

end Standard
