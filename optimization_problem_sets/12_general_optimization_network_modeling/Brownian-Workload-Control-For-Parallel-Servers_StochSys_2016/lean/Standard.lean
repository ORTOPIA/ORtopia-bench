import Contract
import Lean.Elab.Tactic.Omega

namespace Standard

-- Source: L28
-- Scope: One workload coordinate on an integer slice after evaluating the matrix displacement; both free Brownian input and control displacement may be signed.
abbrev Input := Contract.Input

def domain (x : Input) : Prop := 0 ≤ x.work

def row (x : Input) : Prop := x.work = x.noise + x.push

def pass : Input := { work := 3, noise := -1, push := 4 }
def fail : Input := { work := 2, noise := -1, push := 4 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

theorem rearranged (x : Input) : domain x → (row x ↔ x.work - x.noise = x.push) := by
  intro hd
  unfold domain at hd
  unfold row
  omega

end Standard

