import Submission
import PlanGraph
import Mathlib.Tactic.NormNum

namespace ZeroRadius
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4100000
set_option maxRecDepth 13000

/- A unit planning interval with affine trajectories q(t)=s(t)=t,
   no matches at zero radius, and unit inflows. Secant differentiation
   and trapezoidal integration are exact on the affine paths used here.
   Only the radius bound is used for the separation. -/
abbrev Time := Set.Icc (0:ℝ) 1
abbrev p : Parameter := ⟨Time,1⟩
def a : Time := ⟨0,le_rfl,zero_le_one⟩
def b : Time := ⟨1,zero_le_one,le_rfl⟩
def d : Input p where
  start := a
  finish := b
  horizon := 1
  volume := fun _ => 1
  demand0 := fun _ => 0
  supply0 := fun _ => 0
  arrivals := fun _ _ => 1
  vehicles := fun _ _ => 1
  derivative := fun f _ => f b - f a
  differentiable := fun f => ∀ t : Time, f t = f a + t.val * (f b - f a)
  integrate := fun f => (f a + f b)/2
  probability := fun _ _ r _ => r
  distance := fun _ _ r _ => r/2
def x : Plan p := ⟨fun _ => 1,fun _ _ => 0,fun t _ => t.val,fun t _ => t.val⟩
theorem legal : (model p).accepts d := by norm_num [model,d,p]
theorem good : (model p).feasible d x := by
  refine ⟨fun _ => ⟨rfl,rfl⟩,?_,?_,?_⟩
  · intro i
    simp [x,d,a,b]
  · intro t i
    exact ⟨t.property.1,le_rfl,by norm_num [d,x],le_rfl,le_rfl,zero_le_one⟩
  · intro t i
    simp [x,d,a,b]
theorem bad : ¬ (submitted p).feasible d x := by
  intro h
  obtain ⟨n,_,hh⟩ := h.2.2.1
  obtain ⟨m,hm⟩ := hh 0 a
  have r : (0:ℝ) > 0 := hm.2.2.2.1
  exact (lt_irrefl _) r
end
end ZeroRadius

open ZeroRadius
theorem verified : ¬ (∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  obtain ⟨y,hy,he,_⟩ := ((h p).2 d legal x ((WholeReference.model p).value d x)).mp
    ⟨x,good,rfl,rfl⟩
  change y = x at he
  subst y
  exact bad hy
#print axioms verified
