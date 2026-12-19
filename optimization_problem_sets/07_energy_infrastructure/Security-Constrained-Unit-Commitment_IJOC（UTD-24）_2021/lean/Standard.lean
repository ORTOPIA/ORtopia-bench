import Contract

-- P0078
-- Source: L22
-- Scope: System balance and reserve adequacy (L22–24) in one hour with two generators, aggregate bus demand and integer MW.

namespace Standard

abbrev Input := Contract.Input

def domain (_ : Input) : Prop :=
  True

def row (x : Input) : Prop :=
  x.outputA + x.outputB = x.demand ∧ x.required ≤ x.reserveA + x.reserveB

def pass : Input :=
  { outputA := 4, outputB := 6, demand := 10, reserveA := 2, reserveB := 1, required := 3 }

def fail : Input :=
  { outputA := 4, outputB := 6, demand := 10, reserveA := 2, reserveB := 1, required := 4 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
