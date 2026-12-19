import Contract

namespace Standard

-- Source: L36
-- Scope: Symmetric service-count deviation for one bus line k in the current scheduling period. DispatchFlags is the sum of service flags kappa across departure positions h; target denotes S_k, on integer inputs.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.target ∧
  0 ≤ x.dispatchFlags ∧
  0 ≤ x.deviation

def row (x : Input) : Prop :=
  -x.deviation ≤ x.target - x.dispatchFlags ∧ x.target - x.dispatchFlags ≤ x.deviation

def pass : Input := { target := 2, dispatchFlags := 5, deviation := 3 }
def fail : Input := { target := 2, dispatchFlags := 5, deviation := 2 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
