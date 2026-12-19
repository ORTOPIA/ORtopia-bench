import Contract

-- P0008
-- Source: L44
-- Scope: One triggered transfer, equations L44–46. Nonnegative integral amounts, binary visit, and M bounding the preceding stock. The last inequality is written using addition.

namespace Standard

abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  x.visit ≤ 1 ∧ x.stock ≤ x.bound

def row (x : Input) : Prop :=
  x.flow ≤ x.bound * x.visit ∧ x.flow ≤ x.stock ∧ x.stock ≤ x.flow + x.bound * (1 - x.visit)

def pass : Input :=
  { flow := 3, stock := 3, bound := 5, visit := 1 }

def fail : Input :=
  { flow := 2, stock := 3, bound := 5, visit := 1 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
