import Contract

namespace Standard

-- Scope: Energy budget for one bus with two nonzero arc energy contributions and integral nonnegative energy amounts. The indicators select its arcs.
-- Source: L32
abbrev Input := Contract.Input

def domain (v : Input) : Prop :=
  v.usesA ≤ 1 ∧ v.usesB ≤ 1

def row (v : Input) : Prop :=
  v.energyA * v.usesA + v.energyB * v.usesB ≤ v.allowance

def pass : Input := ⟨4, 7, 1, 1, 11⟩
def fail : Input := ⟨4, 7, 1, 1, 10⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

end Standard
