import Contract

namespace Standard

-- Source: L31
-- Scope: Pairwise separation on a non-moving-block segment (both order inequalities). Run times, safety separation and Big-M are integer valued.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.timeI ∧
  0 ≤ x.timeJ ∧
  0 < x.runI ∧
  0 < x.runJ ∧
  0 ≤ x.margin ∧
  0 < x.bigM ∧
  (x.orderIJ = 0 ∨ x.orderIJ = 1)

def row (x : Input) : Prop :=
  x.timeJ + x.runJ + x.margin - x.orderIJ * x.bigM ≤ x.timeI ∧ x.timeI + x.runI + x.margin - (1-x.orderIJ) * x.bigM ≤ x.timeJ

def pass : Input := { timeI := 8, timeJ := 3, runI := 3, runJ := 4, margin := 1, bigM := 30, orderIJ := 0 }
def fail : Input := { timeI := 7, timeJ := 3, runI := 3, runJ := 4, margin := 1, bigM := 30, orderIJ := 0 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
