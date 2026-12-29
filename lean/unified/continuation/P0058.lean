import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
open WholeReference
open scoped BigOperators
noncomputable section

def P : Parameter := ⟨1,1,1,1,0,1,1,fun _ => 1⟩
def req : Demand P 1 := ⟨fun _ _ => true,fun _ _ => true,fun _ _ => 1,fun _ => 1,fun _ _ => 1⟩
def D : Input P := ⟨req,fun _ => req,fun _ _ => true,fun _ _ => true,fun _ _ => 1,
    fun _ => 1,fun _ => 1,fun _ => 1,fun _ => 1,1/2⟩
def noneDone : Allocation P 1 := ⟨fun _ _ _ => false,fun _ _ => false⟩
def X : Plan P := ⟨fun _ => 0,noneDone,fun _ => noneDone,
    fun _ => 1,fun _ => 1,fun _ _ => 1,fun _ => 1,fun _ => 0,1,1⟩
theorem valid : (model P).accepts D := by
  refine ⟨by decide,by decide,by norm_num [D],by norm_num [D],?_,?_⟩
  · intro i
    exact ⟨zero_le_one,fun _ => zero_le_one,fun _ => zero_le_one⟩
  · intro w i
    exact ⟨zero_le_one,fun _ => zero_le_one,fun _ => zero_le_one⟩
theorem usable : (submitted P).feasible D X := by
  unfold submitted
  have n (w : Fin P.scenarios) : P.newRequests w = 1 := rfl
  have one : ∃ a : Nat, (1:ℝ) = (a:ℝ) := ⟨1,by simp⟩
  norm_num [X,D,noneDone,req,P,one,n]

theorem verified : ¬ (∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro he
  apply PlanGraph.candOnly (a := model P) (b := submitted P) D X valid usable _ (he P)
  rintro ⟨y,hy,hx,hv⟩
  change y = X at hx
  subst y
  have h := (hy.2.2.2.1 (0:Fin 1) (0:Fin 2)).2
  norm_num [X,D,P] at h

#print axioms verified
