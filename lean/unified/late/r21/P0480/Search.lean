import Submission
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BoxStudy
open WholeReference Classical
open scoped BigOperators
noncomputable section
abbrev p : Parameter := ⟨1,1,1,8⟩
-- A product of two independent one-generator intervals.
def image : Set (State p) :=
  {y | ∃ a b : ℝ, |a| ≤ 1 ∧ |b| ≤ 1 ∧ ∀ i, y i = (2+a)*(2+b)}
def exactBox : Envelope p := ⟨fun _ => 5, 1, fun _ _ => 4⟩
-- 4+2a+2b+ab ; separating the monomial ab from a,b gives 4+2a+2b+c.
def looseBox : Envelope p := ⟨fun _ => 4, 3,
  fun j _ => if j.val=2 then 1 else 2⟩
theorem limits {y : State p} (h : y ∈ image) (i : Coord p) : 1 ≤ y i ∧ y i ≤ 9 := by
  obtain ⟨a,b,ha,hb,h⟩ := h
  rw [h i]
  obtain ⟨a1,a2⟩ := abs_le.mp ha
  obtain ⟨b1,b2⟩ := abs_le.mp hb
  constructor
  · nlinarith [mul_nonneg (show 0 ≤ 1+a by linarith) (show 0 ≤ 1+b by linarith)]
  · nlinarith [mul_nonneg (show 0 ≤ 1-a by linarith) (show 0 ≤ 2+b by linarith)]
theorem bothCover : covers exactBox image ∧ covers looseBox image := by
  constructor
  · rintro y he
    have hu := limits he (0 : Coord p)
    refine ⟨fun _ => (y 0-5)/4,fun _ => abs_le.mpr ⟨by dsimp; linarith [hu.1],by dsimp; linarith [hu.2]⟩,?_⟩
    intro i
    obtain ⟨a,b,ha,hb,h⟩ := he
    change y i = 5 + ∑ _j : Fin 1, (y 0-5)/4*4
    rw [Fin.sum_univ_one,h i,h 0]
    ring
  · rintro y ⟨a,b,ha,hb,h⟩
    let u : Fin 3 → ℝ := fun j => if j.val=0 then a else if j.val=1 then b else a*b
    refine ⟨u,?_,?_⟩
    · intro j
      change |u j| ≤ 1
      dsimp [u]
      split
      · exact ha
      split
      · exact hb
      rw [abs_mul]
      exact mul_le_one (by assumption) (abs_nonneg _) hb
    · intro i
      change y i = 4 + ∑ j : Fin 3, u j * (if j.val=2 then 1 else 2)
      rw [h i]
      norm_num [u,Fin.sum_univ_succ]
      ring

def online (d : Input p) : Input p := {d with reference := (fun _ => 0), gapTolerance := 10, speedTolerance := 10, inputWeight := 1, speedWeight := 1, gapWeight := 1, decay := 1}
def action (v : ℝ) : Plan p := ⟨fun _ => 0,fun _ _ => v⟩
def boxPlan (d : Input p) (z : Envelope p) (x : Plan p) :=
  ∀ i : Coord p, checkBox (online d) x 0 i (z.center i - radius z i) (z.center i + radius z i)
def direct (d : Input p) (x : Plan p) :=
  ∀ i : Coord p, ∃ a ∈ image, ∃ b ∈ image,
    (∀ y ∈ image, a i ≤ y i ∧ y i ≤ b i) ∧ checkBox (online d) x 0 i (a i) (b i)

theorem directIff (d : Input p) (x : Plan p) :
    direct d x ↔ ∀ i, 1 ≤ x.state 0 i ∧ x.state 0 i ≤ 9 := by
  constructor
  · intro h i
    obtain ⟨a,ha,b,hb,_,hx⟩ := h i
    exact ⟨le_trans (limits ha i).1 hx.2.2.1, le_trans hx.2.2.2 (limits hb i).2⟩
  · intro h i
    refine ⟨fun _ => 1, ⟨-1,-1,by norm_num,by norm_num,fun _ => by norm_num⟩,
      fun _ => 9, ⟨1,1,by norm_num,by norm_num,fun _ => by norm_num⟩,fun _ hy => limits hy i,?_,?_,h i⟩
    · norm_num [online,tolerance]
    · norm_num [online,tolerance]
theorem tight (d : Input p) (x : Plan p) :
    boxPlan d exactBox x ↔ direct d x := by
  rw [directIff]
  have hr (i : Coord p) : radius exactBox i = 4 := by
    change (∑ _ : Fin 1, |(4:ℝ)|) = 4
    norm_num
  simp only [boxPlan,hr]
  norm_num [exactBox,checkBox,online,tolerance]
theorem looseBoundary (d : Input p) :
    boxPlan d looseBox (action 0) ∧ ¬ direct d (action 0) ∧ direct d (action 1) ∧
    objective (online d) (action 0) = 0 ∧ objective (online d) (action 1) = 4 ∧
    (∀ x, direct d x → 4 ≤ objective (online d) x) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have hr (i : Coord p) : radius looseBox i = 5 := by
      change (∑ j : Fin 3, |if j.val=2 then (1:ℝ) else 2|) = 5
      norm_num [Fin.sum_univ_succ]
    simp only [boxPlan,hr]
    norm_num [looseBox,action,checkBox,online,tolerance]
  · rw [directIff]
    intro he
    have h := he (0 : Fin 4)
    norm_num [action] at h
  · rw [directIff]
    norm_num [action]
  · norm_num [objective,weight,online,action]
  · norm_num [objective,weight,online,action,Coord,p,Step]
  · intro x hx
    rw [directIff] at hx
    have h (i : Coord p) : 1 ≤ (x.state 0 i)^2 := by nlinarith [(hx i).1]
    have sum (g : Step p → ℝ) : (∑ t, g t) = g 0 := Fin.sum_univ_one _
    have hs : (∑ _i : Coord p, (1:ℝ)) ≤ ∑ i, (x.state 0 i)^2 :=
       Finset.sum_le_sum (fun i _ => h i)
    norm_num [Coord,p] at hs
    simp [objective,sum,weight,online]
    exact le_trans hs (le_add_of_nonneg_right (sq_nonneg _))
#print axioms bothCover
#print axioms tight
#print axioms looseBoundary
end
end BoxStudy
