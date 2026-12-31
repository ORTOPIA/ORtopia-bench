import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
open WholeReference PlanGraph Classical
open scoped BigOperators
namespace TariffClock
noncomputable section
set_option maxHeartbeats 8500000
set_option maxRecDepth 4300
abbrev q : Parameter := ⟨1,1,1,2,2⟩
def d (first : ℝ) : Input q :=
  ⟨fun _ => first,fun _ => first+1,fun _ _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,
   1,Finset.univ,10,0,1,fun _ => 0,fun _ => 0,fun _ => 1,fun _ _ => 0,
   fun _ => 60,fun _ => 60,60,60,fun _ => 1,fun _ => 1,fun _ _ _ => 0,fun _ => 60,
   fun _ => 100,1,1,fun _ => 1,fun _ _ => 0,fun _ => 1/1000,fun _ => 1/1000,
   1,1,fun _ => 1,fun _ => 1,fun _ => 1,fun s _ => if s.val=0 then 1 else 2⟩
def buy (a : Nat) (s : Site q) (t : Time q) : ℝ :=
  if t.val = 1 ∧ s.val = 1 then 60 else if t.val = 0 ∧ s.val = a then 60 else 0
def plan (a : Nat) : Plan q :=
  ⟨fun _ _ => false,fun _ => true,fun _ => true,fun _ => 9,fun _ => 9,
   fun _ => false,fun _ _ => 0,fun _ => 1,fun _ _ _ => false,fun _ _ _ => 0,
   fun _ _ t => decide (t.val=1),fun _ _ t => if t.val=1 then 60 else 0,fun _ => false,
   fun _ => 0,fun _ => 0,fun s _ t => ⟨buy a s t,0,0,0,0,false⟩,fun _ _ => 0⟩
theorem accepted (r : ℝ) : (model q).accepts (d r) := by norm_num [model,d]
theorem reference (a : Nat) : (model q).feasible (d 0) (plan a) := by
  dsimp only [model,feasible,vehicleOk,chargerOk,energyOk,terminalLoad,siteLoad,d,plan,q]
  norm_num [Time,Site,Trip,Charger,Station,bit,buy,Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero,
    Fin.val_succ,Fin.ext_iff]
  all_goals split_ifs <;> norm_num
theorem candidate : (submitted q).feasible (d 1) (plan 0) := by
  dsimp only [submitted,d,plan,q]
  norm_num [buy,Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_succ,Fin.ext_iff,Fin.val_last]
theorem early : ¬ (model q).feasible (d 1) (plan 0) := by
  intro h
  have bad := (((h.1.2.2 0 1).2 0).2.2 (by decide))
  norm_num [d] at bad
theorem separation : ¬ ∀ p, Equivalent (model p) (submitted p) := by
  intro h
  refine candOnly (a:=model q) (b:=submitted q) (d 1) (plan 0) (accepted _) candidate ?_ (h q)
  rintro ⟨y,hy,hp,_⟩
  change y = plan 0 at hp
  subst y
  exact early hy
def flat (price : Time q → ℝ) (a : Nat) : ℝ :=
  (∑ s : Site q, ∑ _w : Fin 3, ∑ t : Time q, price t * buy a s t)/180
theorem tied (price : Time q → ℝ) : flat price 0 = flat price 1 := by
  norm_num [flat,buy,Time,Site,q,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_succ]
  rw [mul_add (3:ℝ)]
theorem different : (model q).value (d 0) (plan 0) = 5 ∧ (model q).value (d 0) (plan 1) = 6 := by
  dsimp only [model,d,plan,q]
  norm_num [Trip,Site,Time,Station,Charger,bit,buy,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_succ]
end
end TariffClock
#print axioms TariffClock.accepted
#print axioms TariffClock.reference
#print axioms TariffClock.candidate
#print axioms TariffClock.early
#print axioms TariffClock.separation
#print axioms TariffClock.tied
#print axioms TariffClock.different
