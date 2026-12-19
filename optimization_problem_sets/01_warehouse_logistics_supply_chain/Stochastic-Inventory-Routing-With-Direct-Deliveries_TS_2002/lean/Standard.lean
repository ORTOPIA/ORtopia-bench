import Contract

namespace Standard

-- Source: L19
-- Scope: Two customers in the knapsack continuation-value approximation (5). Each allocated trip consumes its customer’s round-trip time. The fleet provides the number of vehicles times the per-vehicle time budget.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 < x.tripA ∧ 0 < x.tripB ∧ 0 ≤ x.countA ∧ 0 ≤ x.countB ∧ 0 < x.fleet ∧ 0 < x.horizon

def row (x : Input) : Prop :=
  x.tripA * x.countA + x.tripB * x.countB ≤ x.fleet * x.horizon

def pass : Input := { tripA := 2, tripB := 3, countA := 2, countB := 2, fleet := 2, horizon := 5 }
def fail : Input := { tripA := 2, tripB := 3, countA := 2, countB := 3, fleet := 2, horizon := 5 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
