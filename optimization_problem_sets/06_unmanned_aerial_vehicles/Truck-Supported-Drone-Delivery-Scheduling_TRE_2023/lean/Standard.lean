import Contract

namespace Standard

-- Source: L50
-- Scope: Return-leg synchronization for a customer c and recovery node j on an integer time grid. The flight lookup is explicitly t^D_{jc}, whereas the selection flag is beta_{cjdk}.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.customerTime ∧
  0 ≤ x.recoveryTime ∧
  0 ≤ x.travelJC ∧
  (x.arcCJ = 0 ∨ x.arcCJ = 1) ∧
  0 < x.bigM

def row (x : Input) : Prop :=
  x.customerTime + x.travelJC - x.bigM * (1-x.arcCJ) ≤ x.recoveryTime

def pass : Input := { customerTime := 3, recoveryTime := 8, travelJC := 5, arcCJ := 1, bigM := 20 }
def fail : Input := { customerTime := 3, recoveryTime := 7, travelJC := 5, arcCJ := 1, bigM := 20 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
