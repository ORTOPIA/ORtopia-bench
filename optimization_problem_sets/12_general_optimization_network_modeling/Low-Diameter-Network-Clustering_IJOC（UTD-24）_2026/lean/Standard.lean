import Contract

namespace Standard

-- Source: L41
-- Scope: Partition constraint (2b) at one vertex that belongs to exactly three admissible sets. Each flag selects the corresponding set.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  (x.setA = 0 ∨ x.setA = 1) ∧
  (x.setB = 0 ∨ x.setB = 1) ∧
  (x.setC = 0 ∨ x.setC = 1)

def row (x : Input) : Prop :=
  x.setA + x.setB + x.setC = 1

def pass : Input := { setA := 0, setB := 1, setC := 0 }
def fail : Input := { setA := 1, setB := 1, setC := 0 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
