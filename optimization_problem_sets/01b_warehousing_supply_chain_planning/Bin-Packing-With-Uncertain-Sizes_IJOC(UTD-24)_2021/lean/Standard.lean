import Contract

namespace Standard

-- Source: L40
-- Scope: Scenario capacity (1d) at one bin, with integer loads, capacity and Big-M. Load aggregates all assigned items. Consider the slice M at least the load and the capacity.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.load ∧
  0 ≤ x.capacity ∧
  0 ≤ x.bigM ∧
  (x.selected = 0 ∨ x.selected = 1) ∧
  x.load ≤ x.bigM ∧ x.capacity ≤ x.bigM

def row (x : Input) : Prop :=
  x.load + (x.bigM - x.capacity) * x.selected ≤ x.bigM

def pass : Input := { load := 6, capacity := 5, bigM := 9, selected := 0 }
def fail : Input := { load := 6, capacity := 5, bigM := 9, selected := 1 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
