import Contract

-- P0172
-- Source: L61
-- Scope: Return of screening results is bounded by waiting plus newly sampled patients at one stage in I_W, one risk group, and one month. Integer patient-count slice.

namespace Standard

abbrev Input := Contract.Input

def domain (_ : Input) : Prop :=
  True

def row (x : Input) : Prop :=
  x.returned ≤ x.waiting + x.newlySampled

def pass : Input :=
  { returned := 4, waiting := 1, newlySampled := 3 }

def fail : Input :=
  { returned := 5, waiting := 1, newlySampled := 3 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
