import Contract

namespace Standard

-- Source: L20
-- Scope: Time compatibility (9) for one pair of distinct bus trips. The first trip’s published end time, the next trip’s start time, service duration and deadhead duration share integer ticks; the binary link activates or relaxes the inequality using the supplied nonnegative M.
abbrev Input := Contract.Input

def domain (x : Input) : Prop :=
  0 ≤ x.left ∧ 0 ≤ x.service ∧ 0 ≤ x.deadhead ∧ 0 ≤ x.right ∧ 0 ≤ x.bigM ∧ (x.link = 0 ∨ x.link = 1)

def row (x : Input) : Prop :=
  x.left + x.service + x.deadhead ≤ x.right + x.bigM * (1 - x.link)

def pass : Input := { left := 9, service := 4, deadhead := 3, right := 15, bigM := 10, link := 0 }
def fail : Input := { left := 9, service := 4, deadhead := 3, right := 15, bigM := 10, link := 1 }

theorem accepts_example : domain pass ∧ row pass := by
  unfold domain row pass
  decide

theorem rejects_example : domain fail ∧ ¬ row fail := by
  unfold domain row fail
  decide

end Standard
