import PlanGraph
import Submission
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 4800000
noncomputable section
open WholeReference
namespace Strict34
-- A self-precedence bit changes the public plan, not the underlying berth schedule.
abbrev p : Parameter := ⟨1,2,1,0,0⟩
def d : Input p := ⟨fun _ => 1,fun _ => 0,fun _ _ => 0,fun _ _ => false,
  fun _ _ => false,fun _ => 0,1,fun _ => 1,1,1⟩
def x : Plan p := ⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ _ => true,
  fun _ _ => false,fun _ _ => 0,fun _ _ _ => false,fun _ _ _ => false,
  fun _ _ => 0,fun _ _ => 0⟩
theorem separate : ¬ ∀ q, PlanGraph.Equivalent (WholeReference.model q) (submitted q) := by
  have hx : (submitted p).feasible d x := by
    dsimp only [submitted]
    simp only [d, x, p, Ship,Period,Crane,Worker,Pos]
    norm_num [p,x,d,Ship,Period,Crane,Worker,Pos,Fin.forall_fin_succ,Fin.sum_univ_succ]
  intro h
  obtain ⟨y,hy,he,_⟩ := ((h p).2 d trivial _ _).mpr ⟨x,hx,rfl,rfl⟩
  change y = x at he
  subst y
  exact Bool.false_ne_true ((hy.1.1 0).2.2.2.2.1.symm)

end Strict34
end
#print axioms Strict34.separate
