import Contract

namespace Standard

-- Scope: One customer and two routes from the feasible route set. Route incidence and selection are binary; enforce exact cover, irrespective of the other customers.
-- Source: L8
abbrev Input := Contract.Input

def domain (v : Input) : Prop :=
  v.visitsA ≤ 1 ∧ v.visitsB ≤ 1 ∧ v.selectsA ≤ 1 ∧ v.selectsB ≤ 1

def row (v : Input) : Prop :=
  v.visitsA * v.selectsA + v.visitsB * v.selectsB = 1

def pass : Input := ⟨1, 1, 0, 1⟩
def fail : Input := ⟨1, 1, 1, 1⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

end Standard
