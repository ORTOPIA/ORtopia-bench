import Contract

namespace Standard

-- Source: L28
-- Scope: Charger count at a single candidate site (6). The binary installation choice gates the count through the supplied bound. This row uses whole chargers; the printed (6)–(10) impose nonnegativity without explicitly imposing integrality on the count.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.capacity ∧ 0 ≤ x.chargers ∧ (x.install = 0 ∨ x.install = 1)

def row (x : Input) : Prop :=
  x.chargers ≤ x.capacity * x.install

def pass : Input := { capacity := 4, install := 1, chargers := 4 }
def fail : Input := { capacity := 4, install := 0, chargers := 1 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
