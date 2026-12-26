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
open private WholeReference.drugDynamics WholeReference.blood WholeReference.bloodFloor WholeReference.schedule WholeReference.bit WholeReference.logPos from WholeReference
-- A pill count outside meal times is not read by the submitted constraints.
abbrev p : Parameter := ⟨1,1,1,0,0⟩
def d : Input p := ⟨fun _ => 0,fun _ => false,1,1,fun _ => 0,0,
    fun _ _ => 0,fun _ _ => 0,fun _ _ => 1,fun _ _ => 1,fun _ => 1,1,
    fun _ => 1,fun _ _ => 0,0,fun _ => 0,fun _ => 1,1,fun _ => 1,
    fun _ => 1,1,1,0,0,fun _ => 0,fun _ => 1,fun _ => 1,fun _ => 1,0⟩
def x (pill : ℕ) : Plan p := ⟨fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,
  fun _ _ => false,fun _ _ _ => 0,fun _ => true,fun _ => 1,fun _ _ => 1,
  fun _ _ => false,fun _ _ _ => 0,fun _ _ => 0,fun _ => pill,fun _ => 0,fun _ => false⟩
theorem separate : ¬ ∀ q, PlanGraph.Equivalent (WholeReference.model q) (submitted q) := by
  have hd : (model p).accepts d := by
    simp only [model,d,p,M,K,T,Q,Function.Injective]
    norm_num [p,d,M,K,T,Q,Fin.forall_fin_succ,Fin.exists_fin_succ,Fin.sum_univ_succ]
  have hl : WholeReference.logPos 1 = 0 := by
    apply Real.exp_injective
    rw [Equiv437.expLog (by norm_num),Real.exp_zero]
  have hx : (model p).feasible d (x 0) := by
    dsimp only [model,WholeReference.drugDynamics,WholeReference.blood,WholeReference.bloodFloor,
         WholeReference.schedule,WholeReference.bit,d,x,p,M,K,T,Q,Level]
    norm_num [hl,p,d,x,M,K,T,Q,Fin.forall_fin_succ,Fin.sum_univ_succ,WholeReference.bit]
  have hx' : (submitted p).feasible d (x 1) := by
    simpa only [submitted,d,x,Bool.false_eq_true,false_implies] using Equiv437.fwd d hd (x 0) hx
  intro h
  obtain ⟨y,hy,he,_⟩ := ((h p).2 d hd _ _).mpr ⟨_,hx',rfl,rfl⟩
  change y = x 1 at he
  subst y
  have bad := hy.2.2.2.1 0
  norm_num [d,x] at bad

end Strict34
end
#print axioms Strict34.separate
