import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
set_option linter.unusedVariables false
set_option maxRecDepth 3600
namespace RawHistory
open WholeReference
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000
abbrev p : Parameter := ⟨2,2,2,2,1,List (Fin 2)⟩
abbrev d : Input p where
  initial := 0
  horizon := 1
  emptyHist := []
  appendSignal := fun h s => s :: h
  allowed := fun _ _ => True
  signalOf := fun _ s => s = 0
  component := fun _ _ => 0
  transition := fun _ _ _ => 1 / 2
  reward := fun _ _ _ => 0
  observation := fun _ _ _ _ => 1

def policy : Plan p := ⟨fun _ h => if (h : List (Fin 2)) = [] then 0 else 1⟩

theorem admitted : (model p).accepts d := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _
    exact List.cons_ne_nil _ _
  · intro a b s t h
    exact And.symm (List.cons.inj h)
  · intro P h x
    change List (Fin 2) at x
    induction x with
    | nil => exact h.1
    | cons a l ih => exact h.2 l a ih
  · intro _ _
    rfl
  · intro i j _
    change Fin 1 at i j
    exact Subsingleton.elim _ _
  · intro f hf
    exact ⟨0, funext fun i => (hf i).symm⟩
  · intro s a _
    refine ⟨?_, ?_⟩
    · norm_num [p,d,Fin.sum_univ_two]
    · intro _
      refine ⟨⟨?_,?_,1,2,by decide,?_⟩, ⟨0,1,by decide,?_⟩, ?_, ?_⟩
      · norm_num [p,d]
      · norm_num [p,d]
      · norm_num [p,d]
      · norm_num [p,d]
      · norm_num [p,d,Fin.sum_univ_one]
      · intro _
        refine ⟨?_, ?_, 1,1,by decide,?_⟩ <;> norm_num [p,d]

theorem blocked : ¬(submitted p).feasible d policy := by
  intro h
  have bad := h.2 0 ([1] : List (Fin 2))
  apply (show (1:Fin 2) ≠ 0 from by decide)
  apply bad
  intro g
  let pred : List (Fin 2) → Prop := fun l => ∀ s ∈ l, s = 0
  have k := g pred
  have v : pred [1] := k (by
    constructor
    · exact fun s h => False.elim (List.not_mem_nil s h)
    · intro a b hb s hs
      rcases List.mem_cons.mp hs with eq | mem
      · exact eq.trans hb.2
      · exact hb.1 s mem)
  exact (by decide : (1:Fin 2) ≠ 0) (v 1 (List.mem_cons_self _ _))

theorem mismatch : ¬ PlanGraph.Equivalent (model p) (submitted p) := by
  apply PlanGraph.refOnly (a := model p) (b := submitted p) d policy admitted (fun _ _ => trivial)
  rintro ⟨y,hy,hp,_⟩
  change y = policy at hp
  subst y
  exact blocked hy
end
end RawHistory
theorem verified : ¬ (∀ p : WholeReference.Parameter, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) :=
  fun h => RawHistory.mismatch (h _)
#print axioms verified
