import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

private def p : Parameter := ⟨0,0,0,fun _ => 0⟩
private def d : Input p := ⟨fun _ _ => false,1/2,fun _ _ => 0,fun _ _ _ => 0,
  fun _ _ => 0,fun _ => 0,fun _ => 0,fun _ _ => 0,fun _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ => 0⟩
private def x : Raw p := ⟨fun _ => false,fun _ _ => false,2,fun _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ _ => 0⟩
theorem verified : ¬ (∀ p : WholeReference.Parameter, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  have hd : (model p).accepts d := by
    change 0 < d.c ∧ d.c + (∑ n, ∑ k, d.d n k) ≠ 0 ∧ 1 / (d.c + ∑ n, ∑ k, d.d n k) ≤ 1 / d.c
    norm_num [d,p,Nest]
  have hx : (model p).feasible d x := by
    refine ⟨?_,?_,?_,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
      fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    · change 1 / (d.c + ∑ n, ∑ k, d.d n k) ≤ x.w
      norm_num [d,p,Nest,x]
    · norm_num [x,d]
    · norm_num [d,p,Nest,x]
  obtain ⟨y, hy, _, _⟩ := ((h p).2 d hd _ _).mp ⟨x, hx, rfl, rfl⟩
  have bad := le_trans hy.2.2.1 hy.2.2.2.1
  norm_num [d,p] at bad
#print axioms verified
end
