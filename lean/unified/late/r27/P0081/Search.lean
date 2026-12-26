import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
namespace Delivery81
-- One vehicle k. Two different requests (one ordinary, one priority),
-- one passenger each, colocated, zero boarding times. Distances g->i
-- and i->station are 1, both inter-request distances 0. Speed, distance
-- cost, fixed cost, acceptable ride time and acceptable other riders 1.
-- Capacity 2. Ready time and earliest pickup zero. All deadlines 10.
-- Ordinary/priority excess rates 1 and 2 for both penalties. T=10, P=2.
noncomputable section
def bit (x : ℝ) : Prop := x=0 ∨ x=1
structure Schedule where
  g1 : ℝ
  g2 : ℝ
  x12 : ℝ
  x21 : ℝ
  s1 : ℝ
  s2 : ℝ
  y : ℝ
  dt : ℝ
  t1 : ℝ
  t2 : ℝ
  t0 : ℝ
  e1 : ℝ
  e2 : ℝ
  z1 : ℝ
  z2 : ℝ
  h1 : ℕ
  h2 : ℕ
def fee (s : Schedule) : ℝ :=
  s.g1+s.g2+s.s1+s.s2+s.y+(s.z1+s.h1)+2*(s.z2+s.h2)
def reference (s : Schedule) : Prop :=
  let b1 := s.x12 + s.s1
  let b2 := s.x21 + s.s2
  let n := b1+b2
  bit s.g1 ∧ bit s.g2 ∧ bit s.x12 ∧ bit s.x21 ∧ bit s.s1 ∧ bit s.s2 ∧ bit s.y ∧
  b1=1 ∧ b2=1 ∧ s.g1+s.x21=b1 ∧ s.g2+s.x12=b2 ∧
  s.g1+s.g2=s.y ∧ s.s1+s.s2=s.y ∧ s.y ≤ 1 ∧
  n=2 ∧ n ≤ 2 ∧ n-1-1-2*(1-b1) ≤ (s.h1 : ℝ) ∧ n-1-1-2*(1-b2) ≤ (s.h2 : ℝ) ∧
  s.t1 - 10*(1-s.x12) ≤ s.t2 ∧ s.t2 - 10*(1-s.x21) ≤ s.t1 ∧
  s.t1+1 - 10*(1-s.s1) ≤ s.t0 ∧ s.t2+1 - 10*(1-s.s2) ≤ s.t0 ∧
  s.dt+1 - 10*(1-s.g1) ≤ s.t1 ∧ s.dt+1 - 10*(1-s.g2) ≤ s.t2 ∧
  0 ≤ s.t1 ∧ s.t1 ≤ 10-1 ∧ 0 ≤ s.t2 ∧ s.t2 ≤ 10-1 ∧
  s.t0 ≤ 10 + 10*(1-b1) ∧ s.t0 ≤ 10 + 10*(1-b2) ∧
  0 ≤ s.t0 ∧ s.t0 ≤ 10 ∧
  s.t0-s.t1-10*(1-b1) ≤ s.e1 ∧ s.t0-s.t2-10*(1-b2) ≤ s.e2 ∧
  s.e1-1 ≤ s.z1 ∧ s.e2-1 ≤ s.z2 ∧ 0 ≤ s.dt ∧ 0 ≤ s.e1 ∧ 0 ≤ s.e2 ∧
  0 ≤ s.z1 ∧ 0 ≤ s.z2
-- delivery for the only nonsingleton subset {1,2}. Singletons are tautologies.
def submitted (s : Schedule) : Prop :=
  reference s ∧ s.x12+s.s1 ≤ s.s1+s.s2 ∧ s.x21+s.s2 ≤ s.s1+s.s2
def cycle : Schedule := ⟨0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0⟩
def trip : Schedule := ⟨1,0,1,0,0,1,1,0,1,1,2,1,1,0,0,0,0⟩
theorem separation :
    (reference cycle ∧ fee cycle = 0) ∧
    (submitted trip ∧ fee trip = 3) ∧
    ∀ s, submitted s → 3 ≤ fee s := by
  refine ⟨?_,?_,?_⟩
  · norm_num [cycle,reference,bit,fee]
  · norm_num [trip,submitted,reference,bit,fee]
  · intro s h
    rcases h with ⟨hr,hc,_⟩
    unfold reference at hr
    dsimp only at hr
    rcases hr with ⟨_,_,_,_,_,_,_,b,_,_,_,g,r,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,z,w⟩
    unfold fee
    linarith [Nat.cast_nonneg (α := ℝ) s.h1, Nat.cast_nonneg (α := ℝ) s.h2]
#print axioms separation
end
end Delivery81
