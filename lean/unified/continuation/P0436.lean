import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 3600
elab "expandHidden " n:ident : tactic => do
  let nm := Lean.Name.num `_private.WholeReference 0 ++ n.getId
  Lean.Elab.Tactic.deltaTarget #[nm]
namespace AbsoluteTime
abbrev p : Parameter := ⟨1,0,0,1,1,2,fun _ => 0⟩
def d : Input p := ⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ _ => 0,fun _ _ => 0,
  fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 1,fun _ => 1,
  fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,
  fun _ => 0,fun _ => 0,fun _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ => 1,
  fun _ => 0,1,fun _ => 0,fun _ => 0,fun _ => .inr 0,fun _ => 0,
  fun i => if i.val = 0 then 1 else 0,fun _ => 1,0⟩
def stand : Dispatch p := ⟨fun _ => 0,fun _ => 0,fun _ => 1,fun _ => 0,fun _ => 0,fun _ => 0,
  fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0⟩
def x : Policy p := ⟨fun _ => 0,fun _ _ => stand⟩
theorem good : (model p).feasible d x := by
  refine ⟨fun b => Fin.elim0 b,?_⟩
  intro h _ t _ ht
  refine ⟨?_,fun e => Fin.elim0 e,?_,fun b => Fin.elim0 b⟩
  · intro i
    expandHidden WholeReference.net
    norm_num [p,d,x,stand,Fin.sum_univ_one]
  · intro g
    norm_num [p,d,x,stand]
theorem diff : ¬ PlanGraph.Equivalent (model p) (submitted p) := by
  refine PlanGraph.refOnly d x ?_ good ?_
  · refine ⟨by decide,⟨rfl,fun a b => ?_⟩,le_refl _,?_,?_,?_,?_,?_,?_,
      fun e => Fin.elim0 e,fun b => Fin.elim0 b, x,good.1,good.2 [] trivial⟩
    · have e : a = b := Subsingleton.elim _ _
      subst b
      exact Relation.ReflTransGen.refl
    · intro t; norm_num [d];split <;> norm_num
    · change (∑ i : Fin 2, if i.val = 0 then (1:ℝ) else 0) = 1
      rw [Fin.sum_univ_two]
      norm_num
    · norm_num [d]
    · norm_num [d,p,Fin.sum_univ_one]
    · norm_num [d]
    · norm_num [d]
  · rintro ⟨y,_,hp,_⟩
    have h := congrArg (fun v : Plan p => v.dispatch [(1,0)] 2) hp
    have off : ((model p).observe d x).dispatch [(1,0)] 2 = none := by
      dsimp only [model]
      expandHidden WholeReference.observation
      dsimp only
      split
      · rename_i ht
        exact False.elim (Nat.lt_irrefl 1 ht.1.2.1)
      · rfl
    have obs : ((submitted p).observe d y).dispatch [(1,0)] 2 = some (y.2 [(1,0)] 2) := by
      dsimp only [submitted,List.foldr,d,p]
      rw [if_pos (by decide)]
    exact Option.noConfusion (obs.symm.trans (h.trans off))
end AbsoluteTime
end
theorem verified : ¬ (∀ p : WholeReference.Parameter, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := fun h => AbsoluteTime.diff (h _)
#print axioms verified
