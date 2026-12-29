import Contract

namespace Standard
-- P0210, mathematical_model.tex L14-L22. All other units are unchanged.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  x.baseResponder ≤ x.capacity ∧ x.postResponder ≤ x.capacity

def row (x : Input) : Prop :=
  x.postResponder + x.shortage = x.baseResponder + x.failedOutput

def pass : Input := ⟨4, 2, 5, 5, 1⟩
def fail : Input := ⟨4, 2, 5, 5, 0⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
