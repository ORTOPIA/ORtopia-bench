import Contract

namespace Standard

-- Source: L24
-- Scope: Flight coverage (2) for one flight, one aircraft and two candidate rotations. Each route has its own incidence and selection flag.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  (x.servesA = 0 ∨ x.servesA = 1) ∧
  (x.selectedA = 0 ∨ x.selectedA = 1) ∧
  (x.servesB = 0 ∨ x.servesB = 1) ∧
  (x.selectedB = 0 ∨ x.selectedB = 1) ∧
  (x.canceled = 0 ∨ x.canceled = 1)

def row (x : Input) : Prop :=
  x.servesA * x.selectedA + x.servesB * x.selectedB + x.canceled = 1

def pass : Input := { servesA := 1, selectedA := 0, servesB := 1, selectedB := 1, canceled := 0 }
def fail : Input := { servesA := 1, selectedA := 0, servesB := 1, selectedB := 1, canceled := 1 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
