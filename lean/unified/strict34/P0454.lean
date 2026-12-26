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
open Advertising
-- A spot sale stored for a viewer outside the target set is ignored by
-- the decoded market. The original output explicitly zeros it.
abbrev p : Parameter := ⟨1,0,1,0⟩
def d : Input p := ⟨fun _ => ∅,fun _ => ∅,fun _ => 0,fun _ => 0,fun _ => 0,
  fun _ => 0,fun _ => 1,fun _ _ => 1,fun _ => 2,fun _ => 1,fun _ => 1,
  1,1,fun _ i => i.val⟩
def x : Decision p := ⟨⟨fun _ _ => 0,fun _ _ => 1⟩,0,fun _ => 0,fun _ _ => 0,
  fun _ => 0,fun _ => 0,fun _ _ => 0,fun _ _ => 0⟩
theorem separate : ¬ ∀ q, PlanGraph.Equivalent (WholeReference.model q) (submitted q) := by
  have hd : (model p).accepts d := by
    dsimp only [model]
    norm_num [d,p,Guarantee,Viewer,Fin.forall_fin_succ]
  have hx : (submitted p).feasible d (pack d x (J d) (G d) (H d)) := by
    refine (Advertising.decode d hd x _ _ _).mpr ⟨rfl,rfl,rfl,?_⟩
    norm_num [Rows,x,d,p,Guarantee,Viewer,Spot,Fin.forall_fin_succ,Fin.sum_univ_succ]
  intro h
  obtain ⟨y,hy,he,_⟩ := ((h p).2 d hd _ _).mpr ⟨_,hx,rfl,rfl⟩
  change y.toPlan = x.toPlan at he
  have e := congrArg (fun t : Plan p => t.spot 0 0) he
  have bad := ((hy.2.2 0).2.1 0).2 (by simp [d])
  change y.spot 0 0 = 1 at e
  exact zero_ne_one (bad.symm.trans e)

end Strict34
end
#print axioms Strict34.separate
