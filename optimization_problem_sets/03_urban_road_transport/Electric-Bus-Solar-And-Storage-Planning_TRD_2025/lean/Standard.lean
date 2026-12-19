import Contract

namespace Standard

-- Source: L17
-- Scope: Terminal power-connection limit for two charger types, with integer charger counts, rated powers and site capacity.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.countA ∧
  0 < x.powerA ∧
  0 ≤ x.countB ∧
  0 < x.powerB ∧
  0 ≤ x.siteCapacity

def row (x : Input) : Prop :=
  x.countA * x.powerA + x.countB * x.powerB ≤ x.siteCapacity

def pass : Input := { countA := 2, powerA := 3, countB := 1, powerB := 5, siteCapacity := 11 }
def fail : Input := { countA := 2, powerA := 3, countB := 1, powerB := 5, siteCapacity := 10 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
