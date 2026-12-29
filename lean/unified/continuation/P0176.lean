import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

private abbrev p : Parameter := ⟨2,1⟩
private def d : Input p := ⟨fun _ => false,fun _ => 0,fun _ => 1,
 fun _ => 0,fun i => if i=0 then -1 else 0,fun _ => 0,fun _ => 0,
 fun _ => 0,fun _ => 1,fun _ => 1,fun _ => 0,fun _ => 0,
 fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 1,fun _ => 0,fun _ => 0,fun _ => 0⟩
private def x : Plan p := ⟨fun _ => 0,fun _ => 0,fun i => if i=0 then 1 else 0,fun _ => 0⟩
theorem verified : ¬ (∀ p : WholeReference.Parameter, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  have hd : (model p).accepts d := by
    change legal d
    simp [legal,d]
  have hx : (model p).feasible d x := by
    change feasible d x
    refine ⟨?_,?_,?_,?_,?_⟩ <;> intro i <;> fin_cases i <;>
      norm_num [d,x,p,flowP,flowQ,magnitudeSq,dotV,crossV,Bus,Edge,Fin.sum_univ_one]
  obtain ⟨⟨y,fp,fq⟩,hy,eq,_⟩ := ((h p).2 d hd _ _).mp ⟨x,hx,rfl,rfl⟩
  change y = x at eq
  subst y
  have h1 := hy.2.1 0
  have h2 := hy.2.2.2.1 0
  norm_num [d,x,p,Bus,Edge,Fin.sum_univ_two,Fin.sum_univ_one] at h1 h2
  have sumTwo (f : Fin p.buses → ℝ) : (∑ i, f i) = f 0 + f 1 := Fin.sum_univ_two f
  simp only [sumTwo] at h2
  have contra := h1.trans h2
  norm_num at contra
#print axioms verified
end
