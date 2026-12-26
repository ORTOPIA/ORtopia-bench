import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Reference (10)-(13), lines 8-22 and 71-80. M=2, N=1, P=2.
   a=(4,4), H=I, gamma=0, epsilon=1 a.s., eta=1, B+D=2I.
   c1=(0,4), c2=(4,0). The manuscript's symbol c has domain R^M
   and explicitly one shared cost per manufacturer across all products.
   We disprove implementability for EVERY choice of these two scalars,
   keeping the same non-cost data, with full global deviation tests. -/
namespace Audit475

theorem positive_definite (x y : ℝ) (h : x ≠ 0 ∨ y ≠ 0) : 0 < x*(2*x)+y*(2*y) := by
  rcases h with h|h
  · nlinarith [sq_pos_of_ne_zero h,sq_nonneg y]
  · nlinarith [sq_nonneg x,sq_pos_of_ne_zero h]

-- u,w are own production, a,b rival production (fixed), x,y retail orders,
-- p,q common wholesale prices. Equations (11), (12), (13).
def trade (u w a b x y p q : ℝ) :=
  0 ≤ u ∧ 0 ≤ w ∧ u+a=x ∧ w+b=y ∧
  0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ p-4+2*x ∧ 0 ≤ q-4+2*y ∧
  x*(p-4+2*x)=0 ∧ y*(q-4+2*y)=0

def profit (c d u w p q : ℝ) := (p-c)*u + (q-d)*w

def best (c d u w a b x y p q : ℝ) :=
  trade u w a b x y p q ∧
  ∀ i j r s v z : ℝ, trade i j a b r s v z →
    profit c d i j v z ≤ profit c d u w p q

def eqm (c d e f p q : ℝ) :=
  best c d 1 0 0 1 1 1 p q ∧ best e f 0 1 1 0 1 1 p q

lemma bounds (x y : ℝ) (h : 0 ≤ y) (k : 0 ≤ x) :
    (4-2*x)*x + (-2-2*y)*y ≤ 2 := by
  nlinarith [sq_nonneg (x-1),sq_nonneg y]

lemma bindprice (x p : ℝ) (hx : 0 < x) (h : x*(p-4+2*x)=0) :
    p=4-2*x := by
  have k := (mul_eq_zero.mp h).resolve_left (ne_of_gt hx)
  linarith

theorem vector_equilibrium : eqm 0 4 4 0 2 2 := by
  constructor
  · refine ⟨by norm_num [trade],?_⟩
    intro i j r s v z h
    rcases h with ⟨hi,hj,hr,hs,_,_,_,_,hv,hz⟩
    subst r
    subst s
    have hq := bindprice _ _ (by linarith : 0 < j+1) hz
    unfold profit
    rw [hq]
    nlinarith [bounds i j hj hi]
  · refine ⟨by norm_num [trade],?_⟩
    intro i j r s v z h
    rcases h with ⟨hi,hj,hr,hs,_,_,_,_,hv,hz⟩
    subst r
    subst s
    have hp := bindprice _ _ (by linarith : 0 < i+1) hv
    unfold profit
    rw [hp]
    nlinarith [bounds j i hi hj]

-- Feasible deviation for the first firm: (3/4,1/4) increases profit by 1/4.
theorem scalar_excluded (c d p q : ℝ) : ¬ eqm c c d d p q := by
  intro h
  have hh := h.1.1
  rcases hh with ⟨_,_,_,_,_,_,_,_,hp,hq⟩
  have pp := bindprice 1 p (by norm_num) hp
  have qq := bindprice 1 q (by norm_num) hq
  have e := h.1.2 (3/4) (1/4) (3/4) (5/4) (5/2) (3/2) (by norm_num [trade])
  unfold profit at e
  linarith

theorem separation :
    eqm 0 4 4 0 2 2 ∧ ¬ ∃ c d p q : ℝ, eqm c c d d p q := by
  exact ⟨vector_equilibrium,fun ⟨c,d,p,q,h⟩ => scalar_excluded c d p q h⟩
end Audit475
#print axioms Audit475.positive_definite
#print axioms Audit475.separation
