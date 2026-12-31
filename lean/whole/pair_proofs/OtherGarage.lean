import Submission
import PlanGraph
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.PushNeg
open WholeReference PlanGraph Classical
open private bit flow charges timing station isEnd from WholeReference
open scoped BigOperators
namespace OtherGarage
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {p : Parameter}


abbrev sample : Parameter := ⟨2,2,1,2,2,1⟩
def num : N sample → Nat
  | .inl (i,false) => i.val+1
  | .inl (i,true) => i.val+3
  | .inr (.inl _) => 5
  | .inr (.inr (.inl k)) => if k.val = 0 then 0 else 7
  | .inr (.inr (.inr k)) => if k.val = 0 then 6 else 8
def clock (i : N sample) : ℝ :=
  if num i = 6 then 95 else if num i = 8 then 1 else if num i = 7 then 0 else 2 * (num i : ℝ)
def sampleD : Input sample :=
  ⟨fun k => k,fun k => k,fun _ => 1,fun i j => if i = j then 0 else 1,
   fun i j => if num i = 5 ∧ num j = 8 then 20 else 1,fun _ _ => 1,
   fun i => if num i = 1 ∨ num i = 2 then 1 else if num i = 3 ∨ num i = 4 then -1 else 0,
   clock,clock,fun i => if 0 < num i ∧ num i < 5 then 1 else 0,fun _ => 10,
   fun m => 100*(m.val : ℝ),fun _ => 1,fun _ => 0,1,1,1,2,100,10,5,100⟩
-- Vehicle 0 drives origin→p0→p1→q0→q1→charger→own destination.
-- Vehicle 1 is idle. Every depot in this instance belongs to one vehicle.
def sampleX : Plan sample :=
  ⟨fun i j k => decide (k.val = 0 ∧ num i < 6 ∧ num j = num i+1),
   fun i _ => clock i,
   fun i k => if k.val = 0 then
      (if num i = 2 ∨ num i = 4 then 1 else if num i = 3 then 2 else 0) else 0,
   fun i k => if k.val = 0 then
      (if num i = 6 then 84 else if num i < 6 then 10-(num i : ℝ) else 10) else 10,
   fun _ => 2,fun _ k b => if k.val = 0 ∧ b = true then 90 else 10,
   fun _ k _ _ => decide (k.val = 0),
   fun _ k b _ => if k.val = 0 then (if b then 90 else 10) else 0⟩

theorem legalData : (model sample).accepts sampleD := by
  norm_num [model,sample,sampleD,M,Fin.forall_fin_succ,Fin.val_succ]
theorem allSum {α β : Type} (P : α ⊕ β → Prop) :
    (∀ x, P x) ↔ (∀ i, P (.inl i)) ∧ (∀ j, P (.inr j)) := by
  constructor
  · exact fun h => ⟨fun i => h (.inl i), fun j => h (.inr j)⟩
  · rintro ⟨l,r⟩ (i|j)
    · exact l i
    · exact r j
theorem submittedPlan : (submitted sample).feasible sampleD sampleX := by
  dsimp only [submitted,sampleD,sampleX,sample]
  simp only [N,K,R,C,M,sample,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Fintype.sum_bool,Fin.sum_univ_one,Fin.sum_univ_two]
  norm_num [allSum,Prod.forall,Fin.forall_fin_succ,Fin.exists_fin_succ,Fin.val_succ,Fin.val_zero,
    Bool.forall_bool,Bool.exists_bool,clock,num,show (0:Fin 2) ≠ 1 by decide,show (1:Fin 2) ≠ 0 by decide]
theorem impossible (x : Plan sample) (hx : (model sample).feasible sampleD x)
    (fee : x.charging 0 0 true = 90) : False := by
  let j : N sample := .inr (.inr (.inr 1))
  have t := (hx.2.1.1 j 0).2.2
  have a := (hx.2.2.1 0 0).2.2.2.1 j (by decide) (by decide)
  rw [fee] at a
  unfold flow bit at a
  split at a <;> norm_num [sampleD,j,clock,num,station] at a t <;> linarith
theorem separation : ¬ ∀ p, Equivalent (model p) (submitted p) := by
  intro h
  refine candOnly (a:=model sample) (b:=submitted sample) sampleD sampleX legalData submittedPlan ?_ (h sample)
  rintro ⟨y,hy,hp,_⟩
  change y = sampleX at hp
  subst y
  exact impossible sampleX hy (by norm_num [sampleX])
end
end OtherGarage
#print axioms OtherGarage.legalData
#print axioms OtherGarage.submittedPlan
#print axioms OtherGarage.impossible
#print axioms OtherGarage.separation
