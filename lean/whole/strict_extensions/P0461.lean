import Parameterized
import PlanGraph
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
noncomputable section
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
namespace Delays
open TwoWaveKitchen
abbrev P : Parameter := ⟨1,1,3⟩
def D : Input P where
 orders := fun _ => {0}
 probability := fun _ => 1
 release := fun _ => 1/2
 cook := fun _ => 0
 fresh := fun _ => 1/2
 outTime := fun _ => 1/4
 backTime := fun _ => 1/4
 between := fun _ _ => 0
 capture := 3/2
 promise := 10
 capacity := 2
def witness : Decision P :=
 ⟨fun _ _ => ⟨⟨1,by decide⟩,⟨2,by decide⟩,0⟩, fun _ _ => 9/4, fun _ _ _ => 5/2⟩
theorem accepted : (model P).accepts D := by
 norm_num [model,P,D,W]
theorem feasibleWitness : (model P).feasible D witness := by
 refine ⟨fun w => ?_,fun a b _ => rfl⟩
 refine ⟨?_,?_,?_⟩
 · intro i _
   refine ⟨by norm_num [witness],by norm_num [D,witness],by norm_num [witness],by norm_num [D,witness],
     by norm_num [D,witness],by norm_num [D,witness,P],by norm_num [D,witness],?_⟩
   intro v t

   by_cases h : used witness w i v t
   · rw [← h.2,← h.1]
     norm_num [witness,used,D,P]
     intro u hu
     by_contra! hlt
     have hsmall : (u.val:ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ hlt
     linarith
   · simp only [if_neg h]
     norm_num [D,witness,P]
 · simp [D]
 · intro v t
   by_cases h : used witness w 0 v t
   · rw [← h.2,← h.1]
     norm_num [D,P,witness,used]
   · simp only [D,Finset.filter_singleton,if_neg h]
     norm_num [P,witness]
theorem valueZero (x : Decision P) : (model P).value D x = 0 := by
 have ht : ((x.job 0 0).depart.val:ℝ) ≤ 3 := by
  exact_mod_cast Nat.le_of_lt_succ (x.job 0 0).depart.isLt
 simp [model,D,P,W]
 change ((x.job 0 0).depart.val:ℝ) ≤ 10 + 2⁻¹
 apply le_trans ht
 norm_num

abbrev Raw (freeArg9 : ℕ) := ((Fin (TwoWaveKitchen.Parameter.leaves P)) → ((Nat) → ((((ℝ) × (Finset (Fin (TwoWaveKitchen.Parameter.orders P)))) × ((Finset ((Fin (TwoWaveKitchen.Parameter.orders P)) × ((Nat) × (Nat)))) × (((Fin freeArg9) → (Finset ((Nat) × (List (Fin (TwoWaveKitchen.Parameter.orders P)))))) × ((Fin freeArg9) → (ℝ))))) × (((Fin (TwoWaveKitchen.Parameter.orders P)) → (((Nat) × (Nat)) × ((Nat) × (Nat)))) × (((Fin (TwoWaveKitchen.Parameter.orders P)) → ((ℝ) × ((ℝ) × (ℝ)))) × ((Nat) → (((Fin freeArg9) → ((ℝ) × (List (Fin (TwoWaveKitchen.Parameter.orders P))))) × ((Fin (TwoWaveKitchen.Parameter.orders P)) → ((ℝ) × ((Fin (TwoWaveKitchen.Parameter.orders P)) → (ℝ)))))))))))
def addDelay {n : ℕ} (x : Raw n) : Raw n :=
 fun w t => ((x w t).1,(x w t).2.1,
   (fun j => let old := (x w t).2.2.1 j; (old.1,old.2.1,old.2.2+1)), (x w t).2.2.2)

variable (freeArg0 : (ℝ)) (freeArg1 : (Finset (Nat))) (freeArg2 : (Finset (Nat))) (freeArg3 : ((Nat) → (Nat))) (freeArg4 : ((Fin (TwoWaveKitchen.Parameter.orders P)) → (Nat))) (freeArg5 : ((Fin (TwoWaveKitchen.Parameter.orders P)) → (ℝ))) (freeArg6 : ((Fin (TwoWaveKitchen.Parameter.orders P)) → (Nat))) (freeArg7 : ((Nat) → (ℝ))) (freeArg8 : ((Fin (TwoWaveKitchen.Parameter.orders P)) → (ℝ))) (freeArg9 : (Nat)) (freeArg10 : ((Fin freeArg9) → (Nat))) (freeArg11 : (ℝ)) (freeArg12 : ((Fin (TwoWaveKitchen.Parameter.leaves P)) → ((Fin (TwoWaveKitchen.Parameter.orders P)) → (Nat)))) (freeArg13 : (((Fin freeArg9) → (Finset (Fin (TwoWaveKitchen.Parameter.orders P)))) → (((Fin (TwoWaveKitchen.Parameter.orders P)) → ((Fin (TwoWaveKitchen.Parameter.orders P)) → (ℝ))) → ((Fin freeArg9) → (List (Fin (TwoWaveKitchen.Parameter.orders P)))))))
theorem stillAdmissible (x : Raw freeArg9) (h : feasibleRows P D freeArg0 freeArg1 freeArg2 freeArg3 freeArg4 freeArg5 freeArg6 freeArg7 freeArg8 freeArg9 freeArg10 freeArg11 freeArg12 freeArg13 x) :
 feasibleRows P D freeArg0 freeArg1 freeArg2 freeArg3 freeArg4 freeArg5 freeArg6 freeArg7 freeArg8 freeArg9 freeArg10 freeArg11 freeArg12 freeArg13 (addDelay x) := by
 rcases h with ⟨a,b,c,d,e,f,g,h,i,j,k⟩
 refine ⟨a,b,c,d,e,?_,g,h,i,j,?_⟩
 · intro w t hw _ _ u hu
   obtain ⟨a',b',c',d',e',f',g',h',i'⟩ := f w t hw u hu
   refine ⟨a',b',c',d',e',f',g',?_,?_⟩
   · exact le_trans h' (le_add_of_nonneg_right zero_le_one)
   · exact le_trans i' (le_add_of_nonneg_right zero_le_one)
 · intro w w' t t' hw
   simp only [addDelay, k w w' t t' hw]
theorem moreCost (x : Raw freeArg9)
 (rank : externalInputs P D freeArg0 freeArg1 freeArg2 freeArg3 freeArg4 freeArg5 freeArg6 freeArg7 freeArg8 freeArg9 freeArg10 freeArg11 freeArg12 freeArg13)
 (hx : feasibleRows P D freeArg0 freeArg1 freeArg2 freeArg3 freeArg4 freeArg5 freeArg6 freeArg7 freeArg8 freeArg9 freeArg10 freeArg11 freeArg12 freeArg13 x) :
 modelValue P D freeArg0 freeArg1 freeArg2 freeArg3 freeArg4 freeArg5 freeArg6 freeArg7 freeArg8 freeArg9 freeArg10 freeArg11 freeArg12 freeArg13 x < modelValue P D freeArg0 freeArg1 freeArg2 freeArg3 freeArg4 freeArg5 freeArg6 freeArg7 freeArg8 freeArg9 freeArg10 freeArg11 freeArg12 freeArg13 (addDelay x) := by
 have r := (rank.2.2.2 0).1
 have rr : freeArg12 0 0 = 0 := by simpa [P,D] using r
 have pend : (0 : I P) ∈ (x 0 1).1.1.2 := by
  have t := (hx.2.2.2.2.2.2.2.2.1 0 0 ⟨by norm_num [D],Nat.zero_le _⟩).1
  change (0 : I P) ∈ (x 0 (Nat.succ 0)).1.1.2
  rw [t]
  simp [D,rr]
 unfold modelValue
 rw [Fin.sum_univ_one,Fin.sum_univ_one]
 apply mul_lt_mul_of_pos_left _ (by norm_num [D])
 apply Finset.sum_lt_sum
 · intro t _
   apply sub_le_sub_right
   exact Finset.sum_le_sum (fun j _ => le_add_of_nonneg_right zero_le_one)
 · refine ⟨1,by simp [D],?_⟩
   apply sub_lt_sub_right
   exact Finset.sum_lt_sum (fun j _ => le_add_of_nonneg_right zero_le_one)
     ⟨0,pend,lt_add_one _⟩

theorem splitValues (rank : externalInputs P D freeArg0 freeArg1 freeArg2 freeArg3 freeArg4 freeArg5 freeArg6 freeArg7 freeArg8 freeArg9 freeArg10 freeArg11 freeArg12 freeArg13) :
 ¬ (∀ v, (∃ x, feasibleRows P D freeArg0 freeArg1 freeArg2 freeArg3 freeArg4 freeArg5 freeArg6 freeArg7 freeArg8 freeArg9 freeArg10 freeArg11 freeArg12 freeArg13 x ∧ modelValue P D freeArg0 freeArg1 freeArg2 freeArg3 freeArg4 freeArg5 freeArg6 freeArg7 freeArg8 freeArg9 freeArg10 freeArg11 freeArg12 freeArg13 x = v) ↔
       (∃ y, PlanGraph.Reachable (model P) D y v)) := by
 intro eq
 obtain ⟨x,h,v⟩ := (eq 0).mpr ⟨_,_,feasibleWitness,rfl,valueZero witness⟩
 obtain ⟨_,w,_,_,u⟩ := (eq _).mp ⟨_,stillAdmissible freeArg0 freeArg1 freeArg2 freeArg3 freeArg4 freeArg5 freeArg6 freeArg7 freeArg8 freeArg9 freeArg10 freeArg11 freeArg12 freeArg13 x h,rfl⟩
 have lt := moreCost freeArg0 freeArg1 freeArg2 freeArg3 freeArg4 freeArg5 freeArg6 freeArg7 freeArg8 freeArg9 freeArg10 freeArg11 freeArg12 freeArg13 x rank h
 exact (ne_of_lt lt) (v.trans ((valueZero w).symm.trans u))
end Delays
#print axioms Delays.accepted
#print axioms Delays.feasibleWitness
#print axioms Delays.valueZero
#print axioms Delays.stillAdmissible
#print axioms Delays.moreCost
#print axioms Delays.splitValues

theorem extensionWitness :
  ∃ p : GParam, ∃ d : GInput p, (WholeReference.model p).accepts d ∧ (∃ x, (WholeReference.model p).feasible d x) ∧ ¬ ∃ aux0 aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13, externalInputs p d aux0 aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 ∧ ∀ v, (∃ x, feasibleRows p d aux0 aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 x ∧ modelValue p d aux0 aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 x = v) ↔ ∃ y, PlanGraph.Reachable (WholeReference.model p) d y v :=
  by
    refine ⟨Delays.P, Delays.D, Delays.accepted, ⟨_,Delays.feasibleWitness⟩, ?_⟩
    rintro ⟨a,b,c,e,f,g,h,i,j,k,l,m,n,r,ok,eq⟩
    exact Delays.splitValues a b c e f g h i j k l m n r ok eq
#print axioms extensionWitness
