import Contract

namespace Standard

-- Source: L11
-- Scope: Capacity feasibility for a positive-probability acceptance pattern on one leg and one itinerary using that leg in two periods. The two binary actions count accepted bookings.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  (x.acceptFirst = 0 ∨ x.acceptFirst = 1) ∧
  (x.acceptSecond = 0 ∨ x.acceptSecond = 1) ∧
  0 ≤ x.initialCapacity

def row (x : Input) : Prop :=
  x.acceptFirst + x.acceptSecond ≤ x.initialCapacity

def pass : Input := { acceptFirst := 1, acceptSecond := 0, initialCapacity := 1 }
def fail : Input := { acceptFirst := 1, acceptSecond := 1, initialCapacity := 1 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
