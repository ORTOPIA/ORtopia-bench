import Submission
import PlanGraph
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.PushNeg
open WholeReference PlanGraph Classical
open scoped BigOperators
namespace DepotMix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7400000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {p : Parameter}



-- The problem prescribes 237 services. All trips start at 10, last ten minutes,
-- and cannot be linked. Both sites are depots and all vehicles are eligible.
abbrev sample : Parameter := ⟨237,2,2,1⟩
def sampleD : Input sample :=
  ⟨fun _ => true,fun _ _ => true,fun _ _ => true,fun _ _ => true,fun _ _ => false,
   fun _ => 10,fun _ => 10,fun _ _ => 1,fun _ _ => 1,fun _ _ => 1,
   fun _ _ _ => 1,fun _ _ _ => 1,fun _ _ _ => 1,fun _ _ => 1,
   9/10,1/10,fun _ => 100,fun _ => 1,100,1,2000,fun n => n.val*60,
   fun _ => 1,1,fun _ _ => 1,fun _ _ => 1,fun _ => 1,fun _ => 1,fun _ => 237⟩
def src (i : Fin 237) : Fin 2 := if i = 0 then 1 else 0
def dest (i : Fin 237) : Fin 2 := if i = 1 then 1 else 0
def sampleX : Plan sample :=
  ⟨fun c i k => decide (c = src i ∧ k = src i),fun i c k => decide (c = dest i ∧ k = src i),
   fun _ _ _ => false,fun i c => decide (c = dest i),
   fun i _ c => decide (c = dest i),fun i _ c => decide (c = dest i),
   fun i _ c => if c = dest i then 3 else 0,fun _ _ _ => 0,fun _ => 89,fun _ _ => 0,
   fun _ => true,fun _ => 237⟩
theorem legalData : (model sample).accepts sampleD := by norm_num [model,sample,sampleD]
theorem total (c : Fin 2) :
  (∑ i : Fin 237, ∑ k : Fin 2, if c = src i ∧ k = src i then 1 else 0 : Nat) =
  (∑ i : Fin 237, ∑ k : Fin 2, if c = dest i ∧ k = src i then 1 else 0 : Nat) := by
  have one (i j : Fin 2) :
      (∑ k : Fin 2, if c = i ∧ k = j then 1 else 0 : Nat) = if c = i then 1 else 0 := by
    by_cases e : c = i <;> simp [e]
  have eq (i : Fin 237) : src (Equiv.swap (0:Fin 237) 1 i) = dest i := by
    have z : Equiv.swap (0:Fin 237) 1 i = Equiv.swap (0:Fin 237) 1 1 ↔ i = 1 :=
      (Equiv.swap (0:Fin 237) 1).injective.eq_iff
    rw [Equiv.swap_apply_right] at z
    simp [src,dest,z]
  simp only [one]
  simp_rw [←eq]
  exact (Equiv.sum_comp _ (fun i => if c = src i then (1:Nat) else 0)).symm
theorem countNat (c : Fin 2) :
  (∑ i : Fin 237, if c = dest i then 1 else 0 : Nat) ≤ 237 := by
  refine le_trans (Finset.sum_le_sum (g:=fun _ => (1:Nat)) ?_) ?_
  · intro i _; split <;> simp
  · simp
theorem countR (c : Fin 2) :
  (∑ i : Fin 237, if c = dest i then 1 else 0 : ℝ) ≤ 237 := by
  refine le_trans (Finset.sum_le_sum (g:=fun _ => (1:ℝ)) ?_) ?_
  · intro i _; split <;> norm_num
  · norm_num

theorem marked {R : Type} [AddCommMonoid R] (a : Fin 2) (v : R) (P : Prop) [Decidable P] :
    (∑ c : Fin 2, if c = a ∧ P then v else 0) = if P then v else 0 := by
  by_cases e : P <;> simp [e]
theorem selected {R : Type} [AddCommMonoid R] (a : Fin 2) (v : R) (P : Prop) [Decidable P] :
    (∑ c : Fin 2, if P ∧ c = a then v else 0) = if P then v else 0 := by
  by_cases e : P <;> simp [e]
theorem submittedPlan : (submitted sample).feasible sampleD sampleX := by
  dsimp only [submitted,sampleD,sampleX,sample]
  simp only [decide_eq_true_eq]
  refine ⟨?_,?_,?_,?_,?_,?_,total,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩

  case refine_29 => intro c; simp only [ite_true,mul_one]; linarith [countR c]
  case refine_30 => intro c; simp only [ite_true,mul_one]; simpa only [Nat.cast_ofNat] using countR c
  case refine_31 => intro c n; exact countNat c
  case refine_1 => intro i j k e; contradiction
  case refine_18 => intro i j k e; exact e.1
  case refine_27 => intro i n c e; have h : n = 0 := Subsingleton.elim _ _; subst n; norm_num at e
  all_goals
    intros
    try simp only [Fin.sum_univ_one,Fin.val_zero,Fin.val_succ,
      Fin.castSucc_zero,Fin.succ_zero_eq_one,Finset.sum_const_zero,
      Bool.false_eq_true,ite_false,ite_true,selected,marked,mul_ite,mul_zero,mul_one,
      Finset.sum_ite_eq',Finset.mem_univ,zero_add,add_zero]
  all_goals try norm_num
  all_goals intros; split_ifs <;> norm_num
theorem impossible : ¬ (model sample).feasible sampleD sampleX := by
  intro hx
  have e := hx.1.2.2.2.2.2 (1:Fin 2) (1:Fin 2)
  have s (i : Fin 237) : (1:Fin 2) = src i ↔ i = 0 := by by_cases h : i = 0 <;> simp [src,h]
  have t (i : Fin 237) : (1:Fin 2) = dest i ↔ i = 1 := by by_cases h : i = 1 <;> simp [dest,h]
  have z (i : Fin 237) : ¬ (i = 1 ∧ i = 0) := by rintro ⟨rfl,v⟩; contradiction
  simp only [sampleX,bit,decide_eq_true_eq,s,t,and_self,z,ite_false,Finset.sum_const_zero] at e
  simp at e
theorem separation : ¬ ∀ p, Equivalent (model p) (submitted p) := by
  intro h
  refine candOnly (a:=model sample) (b:=submitted sample) sampleD sampleX legalData submittedPlan ?_ (h sample)
  rintro ⟨y,hy,hp,_⟩
  change y = sampleX at hp
  subst y
  exact impossible hy
end
end DepotMix
#print axioms DepotMix.legalData
#print axioms DepotMix.total
#print axioms DepotMix.countNat
#print axioms DepotMix.countR
#print axioms DepotMix.submittedPlan
#print axioms DepotMix.impossible
#print axioms DepotMix.separation
