import Contract

namespace Standard

-- Scope: Pickup load row for one vehicle, two pickup nodes and one possible outgoing arc per node. Demands and vehicle capacity are whole seats.
-- Source: L44
abbrev Input := Contract.Input

def domain (v : Input) : Prop :=
  v.servedA ≤ 1 ∧ v.servedB ≤ 1

def row (v : Input) : Prop :=
  v.partyA * v.servedA + v.partyB * v.servedB ≤ v.seats

def pass : Input := ⟨2, 3, 1, 1, 5⟩
def fail : Input := ⟨2, 3, 1, 1, 4⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

end Standard
