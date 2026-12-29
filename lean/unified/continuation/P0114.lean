import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

private def p : Parameter := ⟨0,1,0,1⟩
private def d : Input p := ⟨1,fun _ => 1,fun _ => 0,fun _ => 0,fun _ => 0,
  fun _ => 0,fun _ => 0,0,0,0,0,1,0,0,0,1⟩
private def x : Plan p := ⟨fun _ _ _ => false,fun _ _ => false,fun _ _ => false,fun _ _ => false,
  fun _ _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 1,fun _ => 0,0⟩
theorem verified : ¬ (∀ p : WholeReference.Parameter, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  have emptyS (f : H p → ℝ) : (∑ i, f i) = 0 := Finset.sum_eq_zero (fun i _ => Fin.elim0 i)
  have hd : (model p).accepts d := by
    norm_num [model,p,d,B]
  have hx : (model p).feasible d x := by
    refine ⟨le_rfl,?_,fun b => Fin.elim0 b,?_⟩
    · intro k
      refine ⟨?_,le_rfl,le_rfl,le_rfl,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_,?_,?_,?_,fun h => Fin.elim0 h,fun h => Fin.elim0 h⟩ <;>
        norm_num [emptyS,p,d,x,H]
    · intro i
      rw [Finset.sum_eq_zero (fun (i : B p) _ => Fin.elim0 i)]
      exact Nat.cast_nonneg _
  obtain ⟨y,hy,eq,_⟩ := ((h p).2 d hd _ _).mp ⟨x,hx,rfl,rfl⟩
  change (y : Plan p) = x at eq
  subst y
  have bad := (hy.1 ⟨0,by decide⟩ (by decide)).2.2.2.2.2.1
  exact one_ne_zero bad
#print axioms verified
end
