import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxRecDepth 5500
set_option maxHeartbeats 3600000
namespace SelfBerth
abbrev p : Parameter := ⟨1,2,1,0,0⟩
def d : Input p := ⟨fun _ => 1,fun _ => 0,fun _ _ => 0,fun _ _ => false,fun _ _ => false,fun _ => 0,1,fun _ => 0,1,100⟩
def x : Plan p := ⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ _ => false,fun _ _ => true,fun _ _ => 0,
  fun _ _ _ => false,fun _ _ _ => false,fun _ _ => 0,fun _ _ => 0⟩
theorem diff : ¬ PlanGraph.Equivalent (model p) (submitted p) := by
  refine PlanGraph.candOnly d x trivial ?_ ?_
  · unfold submitted
    dsimp only
    norm_num [d,x,p,Fin.sum_univ_two,Fin.sum_univ_one,Fin.forall_fin_succ]
    have h (f : Fin 2 → Prop) [DecidablePred f] (a : f 0) (b : ¬ f 1) :
        (Finset.univ.filter f).card = 1 := by
      have eq : Finset.univ.filter f = {0} := by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [a]
        · have hj : j = 0 := Subsingleton.elim _ _
          subst j
          change (1 : Fin 2) ∈ Finset.univ.filter f ↔ (1 : Fin 2) ∈ ({0} : Finset (Fin 2))
          simp [b]
      rw [eq,Finset.card_singleton]
    refine ⟨h _ (by norm_num) (by norm_num),h _ (by norm_num) (by norm_num),?_⟩
    change 0 ≤ ∑ _ : Fin 1, (0:ℝ) ∧ (∑ _ : Fin 1,(0:ℝ)) ≤ 0 ∧ 0 ≤ ∑ _ : Fin 1,(0:ℝ)
    simp
  · rintro ⟨y,hy,hx,_⟩
    change y = x at hx
    subst y
    have h : true = false := (hy.1.1 0).2.2.2.2.2
    contradiction
end SelfBerth
end
theorem verified : ¬ (∀ p : WholeReference.Parameter, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := fun h => SelfBerth.diff (h _)
#print axioms verified
