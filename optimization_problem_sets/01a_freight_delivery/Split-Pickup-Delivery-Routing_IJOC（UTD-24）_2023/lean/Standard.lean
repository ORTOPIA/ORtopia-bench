import Contract

namespace Standard

-- Scope: For one pickup customer of positive integral demand and one vehicle, limit its split quantity by min(demand, vehicle capacity) times the number of selected outgoing arcs (one possible arc here).
-- Source: L63
abbrev Input := Contract.Input

def domain (v : Input) : Prop :=
  0 < v.demand ∧ 0 < v.capacity ∧ v.leaves ≤ 1

def row (v : Input) : Prop :=
  v.quantity ≤ min v.demand v.capacity * v.leaves

def pass : Input := ⟨4, 7, 4, 1⟩
def fail : Input := ⟨5, 7, 4, 1⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

end Standard
