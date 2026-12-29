import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

private abbrev p : Parameter := ⟨1,1,0⟩
private def d : Input p := ⟨fun _ => ∅,fun _ => ∅,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => some (-1),
  fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,
  fun _ _ => 0,fun _ _ => 1,fun _ _ => 1,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,
  fun _ _ => 0,fun _ => 0,0,0,0,0⟩
private def x : Plan p := ⟨fun _ => 0,fun _ _ => false,fun _ _ => 0,fun _ _ => 1,fun _ _ => 0,fun _ => 0⟩
theorem verified : ¬ (∀ p : WholeReference.Parameter, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  have hd : (model p).accepts d :=
    ⟨fun k => Fin.elim0 k,fun _ _ hx => by simp [d] at hx,fun _ => zero_lt_one⟩
  have hx : (model p).feasible d x := by
    change feasible d x
    refine ⟨?_,?_,?_,?_,fun k => Fin.elim0 k,?_,?_,?_⟩ <;>
      norm_num [d,x,ready,flag,swaps]
    intro f
    rw [show f = 0 from Subsingleton.elim _ _]
    simp
  obtain ⟨y,hy,_,_⟩ := ((h p).2 d hd _ _).mp ⟨x,hx,rfl,rfl⟩
  have h0 := hy.2.2.2.2.2.2.2.2.2.2.2.1 0
  have h1 := hy.2.2.2.2.2.2.2.2.2.2.2.2.1 0 (-1) rfl
  rw [h1] at h0
  norm_num at h0
#print axioms verified
end
