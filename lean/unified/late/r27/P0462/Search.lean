import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/- P0462. Two customers with iid point mass at 1. Q=2, F=1,
   cost 1 per arc. All four nonempty elementary routes are represented.
   The reference (1) has x<=min(d,q). The manuscript makes X a
   separately supplied set of permitted local choices. If X={0}, the
   attainable minimum cost changes. This is a sensitivity certificate,
   not a claim that the unspecified domain has to be {0}. -/
namespace Audit462
noncomputable section

def firstFill (x : ℝ) := min (x / 1) (min (2-x) 1 / 1)
def qualifies (X : ℝ → Prop) := ∃ x : ℝ, X x ∧ 1 ≤ firstFill x
def printed (x : ℝ) := x ≤ min 1 2
def extra (x : ℝ) := x = 0
def ordinaryInteger (x : ℝ) := (x = 0 ∨ x = 1) ∧ printed x
def covers (X : ℝ → Prop) (a b ab ba : ℕ) :=
  -- a,b: singleton routes. ab,ba: two-customer routes. Binary, exact cover.
  a ≤ 1 ∧ b ≤ 1 ∧ ab ≤ 1 ∧ ba ≤ 1 ∧
  a+ab+ba=1 ∧ b+ab+ba=1 ∧
  ((0 < ab ∨ 0 < ba) → qualifies X)
def cost (a b ab ba : ℕ) := 2*a + 2*b + 3*ab + 3*ba
def optimum (X : ℝ → Prop) (v : ℕ) :=
  (∃ a b ab ba, covers X a b ab ba ∧ cost a b ab ba = v) ∧
  ∀ a b ab ba, covers X a b ab ba → v ≤ cost a b ab ba

lemma allowing_one (X : ℝ → Prop) (ok : X 1) : optimum X 3 := by
  have h : qualifies X := ⟨1,ok,by norm_num [firstFill]⟩
  refine ⟨⟨0,0,1,0,by norm_num [covers,h],rfl⟩,?_⟩
  intro a b ab ba cov
  unfold covers at cov
  rcases cov with ⟨_,_,_,_,ha,hb,_⟩
  unfold cost
  omega

theorem extra_opt : optimum extra 4 := by
  have h : ¬ qualifies extra := by
    rintro ⟨x,hx,g⟩
    unfold extra at hx
    subst x
    norm_num [firstFill] at g
  refine ⟨⟨1,1,0,0,by norm_num [covers],rfl⟩,?_⟩
  intro a b ab ba cov
  rcases cov with ⟨_,_,_,_,ha,hb,hc⟩
  have t := mt hc h
  unfold cost
  omega

theorem scope_difference :
    min (2:ℝ) 1 / 1 = 1 ∧ extra 0 ∧ (∀ x, extra x → printed x) ∧
    optimum printed 3 ∧ optimum ordinaryInteger 3 ∧ optimum extra 4 := by
  refine ⟨by norm_num,rfl,?_,allowing_one _ (by norm_num [printed]),
    allowing_one _ (by norm_num [ordinaryInteger,printed]),extra_opt⟩
  rintro x (hx : x = 0)
  subst x
  norm_num [printed]
end
end Audit462
#print axioms Audit462.scope_difference
