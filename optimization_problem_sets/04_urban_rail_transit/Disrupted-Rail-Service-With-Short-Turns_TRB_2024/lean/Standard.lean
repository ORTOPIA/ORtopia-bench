import Contract

namespace Standard

-- Scope: Successive service departures at one route origin, in seconds. The nine admissible headways are the multiples of 50 from 100 through 500.
-- Source: L20
abbrev Input := Contract.Input

def domain (_ : Input) : Prop :=
  True

def row (v : Input) : Prop :=
  v.departure = v.previous + v.headway ∧ 100 ≤ v.headway ∧ v.headway ≤ 500 ∧ v.headway % 50 = 0

def pass : Input := ⟨300, 450, 150⟩
def fail : Input := ⟨300, 425, 125⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

end Standard
