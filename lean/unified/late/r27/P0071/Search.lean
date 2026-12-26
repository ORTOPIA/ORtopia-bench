import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace Reentry71
-- One flight, ordered path O,A,B,A,D (O,D distinct airports, A,B sectors).
-- Windows O=[1,1], A=[2,4] on BOTH visits, B=[3,3], D=[5,5].
-- Horizon 5, all traversal times one, all capacities one, no connections.
-- Schedule (1,5), unit ground and air delay prices.
abbrev Record := ℤ → ℤ
def reached (s : ℤ) : Record := fun t => if s ≤ t then 1 else 0
def window (w : Record) (lo hi : ℤ) : Prop :=
  ∀ t : ℤ, (w t = 0 ∨ w t = 1) ∧
    (t < lo → w t = 0) ∧ (hi ≤ t → w t = 1) ∧ w (t-1) ≤ w t
def flow (o a b c d : Record) : Prop :=
  window o 1 1 ∧ window a 2 4 ∧ window b 3 3 ∧ window c 2 4 ∧ window d 5 5 ∧
  -- Airport capacity (2),(3); sector capacity (4), both visits counted in A
  (∀ t : ℤ, 1 ≤ t → t ≤ 5 →
    o t - o (t-1) ≤ 1 ∧ d t - d (t-1) ≤ 1 ∧
    (a t - b t) + (c t - d t) ≤ 1 ∧ b t - c t ≤ 1) ∧
  -- (5), all earlier-stage windows, including shifted indices
  a (1+1) ≤ o 1 ∧
  (∀ t : ℤ, 2 ≤ t → t ≤ 4 → b (t+1) ≤ a t ∧ d (t+1) ≤ c t) ∧
  c (3+1) ≤ b 3
def price (o d : Record) : ℤ :=
  let g := 1 * (o 1 - o 0) - 1
  let a := 5 * (d 5 - d 4) - 5 - g
  g + a
-- Original P,W,w: a and c are the records at different positions.
theorem submitted :
    flow (reached 1) (reached 2) (reached 3) (reached 4) (reached 5) ∧
    price (reached 1) (reached 5) = 0 := by
  constructor
  · unfold flow
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro t; simp only [reached]; omega
    · intro t; simp only [reached]; omega
    · intro t; simp only [reached]; omega
    · intro t; simp only [reached]; omega
    · intro t; simp only [reached]; omega
    · intro t h k; simp only [reached]; omega
    · decide
    · intro t h k; simp only [reached]; omega
    · decide
  · decide
-- reference.tex lines 22-29 and 48-52 use the same record w^A at both positions.
theorem incompatible : ¬ ∃ o a b d : Record, flow o a b a d := by
  rintro ⟨o,a,b,d,_,_,hb,_,hd,cap,_,h,_⟩
  have b3 : b 3 = 1 := (hb 3).2.2.1 (by decide)
  have b2 : b 2 = 0 := (hb 2).2.1 (by decide)
  have d2 : d 2 = 0 := (hd 2).2.1 (by decide)
  have pass : b 3 ≤ a 2 := (h 2 (by decide) (by decide)).1
  have space := (cap 2 (by decide) (by decide)).2.2.1
  omega
theorem separation :
    (∃ o a b c d : Record, flow o a b c d ∧ price o d = 0) ∧
    ¬ ∃ o a b d : Record, flow o a b a d :=
  ⟨⟨_,_,_,_,_,submitted⟩, incompatible⟩
#print axioms submitted
#print axioms incompatible
#print axioms separation
end Reentry71
