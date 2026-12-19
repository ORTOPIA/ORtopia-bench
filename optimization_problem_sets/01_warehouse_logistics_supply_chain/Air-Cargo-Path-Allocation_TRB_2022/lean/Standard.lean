import Contract

namespace Standard

-- Source: L30
-- Scope: Booking demand split at one booking with two available paths. Path allocations and offloaded volume are specialized to positive integer amounts.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 < x.pathA ∧
  0 < x.pathB ∧
  0 < x.offloaded ∧
  0 < x.demand

def row (x : Input) : Prop :=
  x.pathA + x.pathB + x.offloaded = x.demand

def pass : Input := { pathA := 3, pathB := 2, offloaded := 1, demand := 6 }
def fail : Input := { pathA := 3, pathB := 2, offloaded := 2, demand := 6 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
