import Contract

namespace Standard

-- Source: L46
-- Scope: One logical qubit and hardware site at a time with a successor layer. Specialize (1d) to two possible destination sites, including the stay transition.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  (x.occupies = 0 ∨ x.occupies = 1) ∧
  (x.goesFirst = 0 ∨ x.goesFirst = 1) ∧
  (x.goesSecond = 0 ∨ x.goesSecond = 1)

def row (x : Input) : Prop :=
  x.occupies = x.goesFirst + x.goesSecond

def pass : Input := { occupies := 1, goesFirst := 0, goesSecond := 1 }
def fail : Input := { occupies := 1, goesFirst := 1, goesSecond := 1 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
