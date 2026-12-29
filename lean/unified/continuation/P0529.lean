import Submission
import PlanGraph
import Mathlib.Tactic.NormNum

namespace BayWindow
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4100000
set_option maxRecDepth 13000

/- A homogeneous loop. Integrands in the two triangular loads are affine
   at each integration step. Trapezoid quadrature is exact for them.
   The reference extends demand periodically, whereas the submitted
   con_bay condition rejects a window crossing both endpoints. -/
abbrev p : Parameter := ()
def d : Input p where
  circumference := 2
  capacity := 1
  minHead := 1
  stopLoss := 0
  walkSpeed := 1
  cruise := 1
  transferPenalty := 0
  timeValue := 1
  kmRate := 1
  hourRate := 1
  lineRate := 1
  stopRate := 1
  demand := fun _ _ => 1
  slowDemand := fun _ f => ∀ a b, f a b = 1
  slowContinuous := fun _ f => ∀ a, f a = f 0
  finiteLine := fun _ f => ∀ a, f a = f 0
  integral := fun a b f => (b-a)*(f a + f b)/2
def x : Plan p := ⟨1,1,1,1,fun _ => 1,fun _ => 3⟩
theorem legal : (model p).accepts d := by norm_num [model,d]
theorem good : (model p).feasible d x := by
  refine ⟨?_,?_,?_,⟨0,?_,?_,?_,?_⟩,⟨0,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  all_goals norm_num [d,x]
theorem bad : ¬ (submitted p).feasible d x := by
  intro h
  have hw := (h.2.2.1 1 (by norm_num [d])).2.2
  norm_num [d,x] at hw
end
end BayWindow

open BayWindow
theorem verified : ¬ (∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  obtain ⟨y,hy,he,_⟩ := ((h p).2 d legal x ((WholeReference.model p).value d x)).mp
    ⟨x,good,rfl,rfl⟩
  change y = x at he
  subst y
  exact bad hy
#print axioms verified
