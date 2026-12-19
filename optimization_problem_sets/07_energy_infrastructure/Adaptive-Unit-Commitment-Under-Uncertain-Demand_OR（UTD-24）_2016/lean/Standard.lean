import Contract

namespace Standard

-- Source: L99
-- Scope: Unit commitment transition at a generator and time t, including the previous commitment, startup and shutdown flags.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  (x.current = 0 ∨ x.current = 1) ∧
  (x.prior = 0 ∨ x.prior = 1) ∧
  (x.startup = 0 ∨ x.startup = 1) ∧
  (x.shutdown = 0 ∨ x.shutdown = 1)

def row (x : Input) : Prop :=
  x.current - x.prior = x.startup - x.shutdown

def pass : Input := { current := 0, prior := 1, startup := 0, shutdown := 1 }
def fail : Input := { current := 0, prior := 1, startup := 1, shutdown := 0 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
