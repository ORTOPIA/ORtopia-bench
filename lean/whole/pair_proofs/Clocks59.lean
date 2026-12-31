import PlanGraph
import Submission

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500
open WholeReference PlanGraph MeasureTheory
open scoped BigOperators
namespace Clocks59
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable

-- One type, positive arrival and abandonment rates. Zero rewards isolate the
-- feasibility issue. At every chronological absolute time this policy idles.
-- It is still a probability distribution on actions at every other argument.
def P : Parameter := ⟨1⟩
def D : Input P := ⟨fun _ => 1,fun _ => 1,fun _ _ => 0⟩
def idle : Action P := fun _ _ => 0
def two : Action P := fun _ _ => 2

def act (n : ℕ) (h : Fin n → Step P) (e : Event P) : Action P :=
  if ∀ i, (h i).1.1 < e.1 then idle else two

def pi : Plan P :=
  ⟨fun n h e a => if a = act n h e then 1 else 0⟩

theorem normalized (n : ℕ) (h : Fin n → Step P) (e : Event P) :
    (∑' a, pi.probability n h e a) = 1 := by
  simp [pi]

def append (n : ℕ) (h : Fin n → Step P) (e : Event P) (a : Action P) :
    Fin (n+1) → Step P :=
  Fin.snoc h (e,a)

def beforeTime (n : ℕ) (h : Fin n → Step P) (t : ℝ) : Prop :=
  ∀ i, (h i).1.1 ≤ t

theorem appendBefore (n : ℕ) (h : Fin n → Step P) (e : Event P) (a : Action P)
    (he : ∀ i, (h i).1.1 < e.1) : beforeTime (n+1) (append n h e a) e.1 := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [append]
  · simpa [append] using (he j).le

-- Conditional zero rewards, with the only invariant needed for chronological
-- extension. The candidate requires forward closure for all feasible actions.
def X : (submitted P).Raw D :=
  (pi, append, fun n h t _ => (beforeTime n h t, fun _ _ => 0))

theorem submittedFeasible : (submitted P).feasible D X := by
  refine ⟨?_,?_,?_,?_⟩
  · intro n h e a
    simp [X,append]
  · exact fun i => Fin.elim0 i
  · intro used n h t z history u i b event
    let e : Event P := (u,i,b)
    have early : ∀ j, (h j).1.1 < e.1 := fun j => lt_of_le_of_lt (history j) event.1
    have ha : act n h e = idle := if_pos early
    refine ⟨normalized n h e,?_⟩
    intro a
    refine ⟨?_,?_,fun _ => appendBefore n h e a early⟩
    · change 0 ≤ pi.probability n h e a
      simp only [pi]
      split <;> simp
    · intro bad
      change pi.probability n h e a = 0
      unfold pi
      simp only [ha]
      by_cases h0 : a = idle
      · subst a
        exfalso
        apply bad
        simp [used,idle]
      · exact if_neg h0
  · simp [X,D]

-- In the reference the path records *holding times*, as in its cumulative
-- epoch definition. The first two events can be arrivals after delays 2,1.
-- The two observed event coordinates then decrease despite the physical
-- epochs 2,3 increasing. A raw identity map asks this policy for two pairs
-- out of just two people, which no reference run can permit.
def path : Path P := fun j => ((if j = 0 then 2 else 1, (0 : Fin 1), true), idle)

theorem noRun (r : Run P) (h : (model P).feasible D r) (same : r.policy = pi) : False := by
  have row := (h.2.2.1 1 path).1 two
  have late : ¬ ∀ i : Fin 1, (path i.val).1.1 < (path 1).1.1 := by
    intro all
    have lt : (2 : ℝ) < 1 := all 0
    have h12 : (1 : ℝ) ≤ 1 + 1 := le_add_of_nonneg_right zero_le_one
    rw [one_add_one_eq_two] at h12
    exact (not_lt.mpr h12) lt
  have pos : 0 < r.policy.probability 1 (fun i => path i.val) (path 1).1 two := by
    rw [same]
    have ha : act 1 (fun i => path i.val) (path 1).1 = two := if_neg late
    simp only [pi,ha,if_true,zero_lt_one]
  have bound := (row.2 pos).1 (0 : Fin 1)
  have impossible : 2 * 2 ≤ 2 :=
    le_trans (le_trans (Nat.le_add_right (2*2) _) (Nat.le_add_right _ _))
      (le_trans bound (Nat.succ_le_succ (Nat.sub_le 1 _)))
  exact (by decide : ¬ 2 * 2 ≤ 2) impossible

theorem separation :
    ¬ ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro all
  refine candOnly (a := model P) (b := submitted P) D X ?_ submittedFeasible ?_ (all P)
  · exact ⟨Nat.zero_lt_succ _,fun _ => ⟨zero_lt_one,zero_lt_one⟩,fun _ _ => rfl⟩
  · rintro ⟨r,hr,hp,_⟩
    exact noRun r hr hp

end
end Clocks59
#print axioms Clocks59.normalized
#print axioms Clocks59.submittedFeasible
#print axioms Clocks59.noRun
#print axioms Clocks59.separation
