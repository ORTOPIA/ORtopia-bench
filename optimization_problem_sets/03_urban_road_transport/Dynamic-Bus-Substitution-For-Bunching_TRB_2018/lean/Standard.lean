import Contract
import Lean.Elab.Tactic.Omega

namespace Standard

-- Source: L37
-- Scope: One standby vehicle, integer remaining-time ticks and nonnegative epoch duration; the binary flag encodes availability in (26)–(28).
abbrev Input := Contract.Input

def domain (x : Input) : Prop := 0 ≤ x.remaining ∧ 0 ≤ x.delta ∧ (x.flag = 0 ∨ x.flag = 1)

def row (x : Input) : Prop := -x.flag < x.remaining ∧ x.remaining ≤ (x.remaining + x.delta) * (1 - x.flag)

def pass : Input := { remaining := 0, delta := 1, flag := 1 }
def fail : Input := { remaining := 1, delta := 1, flag := 1 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

theorem rearranged (x : Input) : domain x → (row x ↔ (x.flag = 1 ↔ x.remaining = 0)) := by
  intro hd
  obtain ⟨hr, hd, hf | hf⟩ := hd
  · simp [row, hf]
    omega
  · simp [row, hf]
    omega

end Standard

