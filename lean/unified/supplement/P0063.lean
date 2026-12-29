import Submission
import PlanGraph
import Mathlib.Algebra.BigOperators.Fin
set_option linter.unusedVariables false
set_option maxRecDepth 3600
open scoped BigOperators
open WholeReference
namespace HubSums
set_option linter.unusedVariables false
set_option maxHeartbeats 1800000
theorem total_sum (n : ℕ) (f : Fin n → ℝ) :
    Audit.total n f = ∑ i, f i := by
  induction n with
  | zero => exact (Fin.sum_univ_zero f).symm
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    exact congrArg (fun a => a + f (Fin.last n)) (ih fun i => f i.castSucc)
theorem bool01 (b : Bool) :
    (if b then (1:ℝ) else 0) = 0 ∨ (if b then (1:ℝ) else 0) = 1 := by
  cases b <;> simp
theorem shift {a b c e : ℕ} (f : Fin a → Fin b → Fin c → Fin e → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ l, ∑ i, ∑ j, ∑ k, f i j k l := by
  conv => rhs; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  conv => rhs; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  exact Finset.sum_comm

theorem legal {p : Parameter} (d : Input p) (x : Plan p) :
    (model p).feasible d x ↔ (submitted p).feasible d x := by
  simp only [model,submitted,P0063.reference,total_sum,Audit.bit]
  constructor
  · rintro ⟨a,b,c,e,f,g,h,j⟩
    refine ⟨a,b,c,e,f,?_,h,fun _ _ => bool01 _,fun _ _ _ => bool01 _,j⟩
    intro i k
    rw [Finset.sum_comm]
    exact g i k
  · rintro ⟨a,b,c,e,f,g,h,_,_,j⟩
    refine ⟨a,b,c,e,f,?_,h,j⟩
    intro i k
    rw [Finset.sum_comm]
    exact g i k

theorem fee {p : Parameter} (d : Input p) (x : Plan p) :
    (model p).value d x = (submitted p).value d x := by
  simp only [model,submitted,P0063.referenceCost,P0063.baseCost,total_sum,Audit.bit,add_assoc,mul_assoc]
  apply congrArg (fun y : ℝ => _ + y)
  apply congrArg (fun y : ℝ => _ + y)
  apply congrArg (fun y : ℝ => _ + y)
  exact shift (fun t k l i => d.dist k l * (d.alpha k l t * x.flow i k l t))
end HubSums
theorem verified : ∀ p : WholeReference.Parameter, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro p
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x h
    exact ⟨x,(HubSums.legal d x).mp h,rfl,(HubSums.fee d x).symm⟩
  · intro d hd x h
    exact ⟨x,(HubSums.legal d x).mpr h,rfl,HubSums.fee d x⟩
#print axioms verified
