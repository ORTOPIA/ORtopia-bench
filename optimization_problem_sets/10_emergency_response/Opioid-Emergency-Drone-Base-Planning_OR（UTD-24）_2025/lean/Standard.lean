import Contract

namespace Standard

-- Source: L37
-- Scope: Base opening versus fleet level (9c) at one base with binary indicators for one and two drones. The separate exclusivity constraint (9e) is outside this row.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  (x.opened = 0 ∨ x.opened = 1) ∧
  (x.oneDrone = 0 ∨ x.oneDrone = 1) ∧
  (x.twoDrones = 0 ∨ x.twoDrones = 1)

def row (x : Input) : Prop :=
  x.opened ≤ x.oneDrone + 2 * x.twoDrones ∧ x.oneDrone + 2 * x.twoDrones ≤ 2 * x.opened

def pass : Input := { opened := 1, oneDrone := 0, twoDrones := 1 }
def fail : Input := { opened := 0, oneDrone := 1, twoDrones := 0 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
