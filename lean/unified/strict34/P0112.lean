import Proof
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 4800000
noncomputable section
open WholeReference
namespace Strict34
open private WholeReference.bit WholeReference.drove WholeReference.rode WholeReference.routeFlows WholeReference.times WholeReference.transfers from WholeReference
-- A stored self-loop is masked out in the proof of the decoded graph.
abbrev p : Parameter := ⟨2,1,0⟩
def d : Input p :=
  ⟨fun i j => decide (i ≠ j),fun _ _ => 1,fun _ _ => 0,fun _ => 0,fun _ => 1,
    fun _ => 0,fun _ => 1,fun _ => 1,fun _ => 1,1,1,1,1,1,1⟩
def x : Plan p :=
  ⟨fun i _ _ => decide (i=0),fun _ _ _ _ => false,fun _ _ => 0,
    fun _ _ => 0,fun _ _ => 0,fun _ _ _ => 0,fun _ _ _ => 0,fun _ _ _ _ => false,
    fun _ _ => false,fun _ _ => 0⟩
theorem separate : ¬ ∀ q, PlanGraph.Equivalent (WholeReference.model q) (submitted q) := by
  have hd : (model p).accepts d := by
    norm_num [d,p,model,N,K,R,Fin.forall_fin_succ]
  have hx : (submitted p).feasible d x := by
    apply (same d hd x).mpr
    dsimp only [gold, WholeReference.model]
    norm_num [d,x,p,mask,WholeReference.bit,WholeReference.routeFlows,
      WholeReference.times,WholeReference.drove,WholeReference.rode,WholeReference.transfers,
      N,K,R,Fin.forall_fin_succ,Fin.sum_univ_succ]
  intro h
  obtain ⟨y,hy,he,_⟩ := ((h p).2 d hd _ _).mpr ⟨x,hx,rfl,rfl⟩
  change y = x at he
  subst y
  have bad := hy.2.2.2.1 0 0 0 rfl
  exact Bool.false_ne_true bad.1.symm

end Strict34
end
#print axioms Strict34.separate
