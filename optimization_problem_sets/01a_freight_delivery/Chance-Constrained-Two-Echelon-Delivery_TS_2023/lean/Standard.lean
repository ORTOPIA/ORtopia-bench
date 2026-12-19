import Contract

-- P0463
-- Source: L8
-- Scope: Master coverage equality (2), one customer and two tour-trees. Binary incidence and selection keep an unserved customer and a doubly served customer distinguishable.

namespace Standard

abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  x.incidenceA ≤ 1 ∧ x.incidenceB ≤ 1 ∧ x.chosenA ≤ 1 ∧ x.chosenB ≤ 1

def row (x : Input) : Prop :=
  x.incidenceA * x.chosenA + x.incidenceB * x.chosenB = 1

def pass : Input :=
  { incidenceA := 1, incidenceB := 1, chosenA := 1, chosenB := 0 }

def fail : Input :=
  { incidenceA := 1, incidenceB := 1, chosenA := 1, chosenB := 1 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
