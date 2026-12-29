import Submission
import PlanGraph
import Mathlib.Tactic.NormNum

namespace OutsideState
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4100000
set_option maxRecDepth 13000

/- The first lemma is independent of the stochastic operators. The public
   predicate slots below are evaluated on a single zero trace. This is a
   counterexample to the unrestricted Lean interface, not a Brownian law. -/
theorem forced {q : Parameter} (a : Input q) (u : Plan q)
    (h : (submitted q).feasible a u) (z : Fin q.nBuffer → ℝ) :
    u.action z = u.action (fun i => max (z i) 0) := h.1 z
abbrev p : Parameter := ⟨Unit,1⟩
def d : Input p where
  upstream := 0
  routing := fun _ => 0
  eta := fun _ => 0
  beta := fun _ => 0
  initial := fun _ => 0
  hold := fun _ => 1
  ctrlCost := fun _ => 1
  serviceSCV := fun _ => 1
  serviceRate := 1
  arrivalSCV := 0
  discountRate := 1
  cov := fun _ _ => 1
  positiveDefinite := fun A => 0 < A 0 0
  brownian := fun A b => A 0 0 = 1 ∧ ∀ w t i, b w t i = 0
  noise := fun _ _ _ => 0
  stateOf := fun _ _ _ _ => 0
  pushOf := fun _ _ _ _ => 0
  measurablePolicy := fun f => ∀ a i, f a i = min (a i) 0
  continuousPath := fun f => ∀ t, f t = f 0
  nonanticipating := fun f => ∀ w t, f w t = f () t
  incrementMass := fun f _ => f 1 - f 0
  almostSure := fun P => P ()
  expectation := fun f => f ()
  integral := fun t f => t * f 0
  halfLineIntegral := fun f => f 0
def x : Plan p := ⟨fun z i => min (z i) 0⟩
theorem legal : (model p).accepts d := by
  norm_num [model,d,p,Fin.sum_univ_one]
  exact ⟨fun _ => Subsingleton.elim _ _,fun _ _ _ _ => Subsingleton.elim _ _⟩
theorem good : (model p).feasible d x := by
  refine ⟨fun _ _ => rfl,?_,⟨fun _ _ => rfl,fun _ _ => rfl⟩,?_,?_⟩
  · intro z hz i
    simp [x,d,min_eq_right (hz i)]
  · intro i
    simp [x,d]
  · intro t _ i
    simp [x,d]
theorem bad : ¬ (submitted p).feasible d x := by
  intro h
  have z := congrFun (forced d x h (fun _ => -1)) 0
  norm_num [x] at z
end
end OutsideState

open OutsideState
theorem verified : ¬ (∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  obtain ⟨y,hy,he,_⟩ := ((h p).2 d legal x ((WholeReference.model p).value d x)).mp
    ⟨x,good,rfl,rfl⟩
  change y = x at he
  subst y
  exact bad hy
#print axioms verified
