import Contract

namespace Standard

-- Scope: One driver offered at most one candidate order, with positive integer decline attractiveness. Cross-multiply the choice probability on the hundredths grid by its positive menu denominator.
-- Source: L33
abbrev Input := Contract.Input

def domain (v : Input) : Prop :=
  0 < v.decline ∧ v.listed ≤ 1 ∧ v.orderPct ≤ 100

def row (v : Input) : Prop :=
  v.orderPct * (v.decline + v.attract * v.listed) = 100 * v.attract * v.listed

def pass : Input := ⟨3, 1, 1, 75⟩
def fail : Input := ⟨3, 1, 0, 75⟩

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row
  decide

end Standard
