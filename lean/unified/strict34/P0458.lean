import Proof
set_option autoImplicit false
set_option maxRecDepth 7200
set_option maxHeartbeats 3500000
noncomputable section
open WholeReference Probe
open scoped BigOperators
namespace Strict34
-- The raw public plan also exposes the conditional relaxation, independently
-- of the agreement already proved for the primary volume and cost.
abbrev p : Parameter := ⟨1,0⟩
def d : Input p := ⟨fun _ => 1,fun _ _ => 1,fun _ _ => 1,0,0,fun _ => 0,[(0,0)]⟩
def m : Volumes p := ⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ _ => 0,fun _ _ => 0⟩
theorem separate : ¬ ∀ q, PlanGraph.Equivalent (WholeReference.model q) (submitted q) := by
  have hd : (gold p).accepts d := by
    have ht : StrictMono (fun _ : Outcome p => (1 : ℝ)) := by
      intro i j hij
      have h : i = j := by
        have hi : i.val < 1 := i.isLt
        have hj : j.val < 1 := j.isLt
        exact Fin.ext (by omega)
      exact (ne_of_lt hij h).elim
    norm_num [gold,model,p,d,Public,Outcome,Fin.forall_fin_succ,Fin.sum_univ_succ]
    exact ht
  have hs : supported d d.realized := by simp [supported,d]
  have hm : lp d d.resource d.probes d.arrivals m := by simp [lp,m,d]
  obtain ⟨x,hx,_,_⟩ := (planning hd m (score d m)).mpr ⟨hm,rfl⟩
  obtain ⟨h,b,z,hstep,_⟩ := fromGold hd hs x hx
  let y : Plan p := { (gold p).observe d x with
    conditionalRelaxation := fun l i j u v a => halfValue d l i j u v a + 1 }
  let a : Data p := (y,x.solution,h,b,z)
  have ha : (submitted p).feasible d a := hstep
  intro he
  obtain ⟨w,_,plan,_⟩ := ((he p).2 d hd _ _).mpr ⟨a,ha,rfl,rfl⟩
  have diff := congrArg (fun t : Plan p => t.conditionalRelaxation [] 0 0 0 0 .reject) plan
  change halfValue d [] 0 0 0 0 .reject = halfValue d [] 0 0 0 0 .reject + 1 at diff
  linarith

end Strict34
end
#print axioms Strict34.separate
