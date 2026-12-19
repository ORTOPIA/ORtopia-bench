import Contract

namespace Standard

-- Source: L33
-- Scope: Exactly one service option for a direct-delivery customer (2), with one eligible occasional courier and one locker fleet. The three flags follow the source order.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  (x.direct = 0 ∨ x.direct = 1) ∧
  (x.occasional = 0 ∨ x.occasional = 1) ∧
  (x.lockerFleet = 0 ∨ x.lockerFleet = 1)

def row (x : Input) : Prop :=
  x.direct + x.occasional + x.lockerFleet = 1

def pass : Input := { direct := 0, occasional := 1, lockerFleet := 0 }
def fail : Input := { direct := 1, occasional := 1, lockerFleet := 0 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
