import Contract

namespace Standard

-- Source: L20
-- Scope: Terminal inventory restriction (4). For a finite two-outcome demand law with positive mass on each outcome, cumulative unit sales on both outcomes must respect the common stock.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.salesA ∧ 0 ≤ x.salesB ∧ 0 ≤ x.stock

def row (x : Input) : Prop :=
  x.salesA ≤ x.stock ∧ x.salesB ≤ x.stock

def pass : Input := { salesA := 2, salesB := 5, stock := 5 }
def fail : Input := { salesA := 2, salesB := 6, stock := 5 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
