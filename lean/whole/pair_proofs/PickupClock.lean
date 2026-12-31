import Submission
import PlanGraph
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.PushNeg
open WholeReference PlanGraph Classical
open private bit drove rode routeFlows times transfers from WholeReference
open scoped BigOperators
namespace PickupClock
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {p : Parameter}


-- One vehicle goes 0→1→2→3. The passenger travels 1→2. All physical road
-- durations are one. No dummy arc, transfer or unused coordinate is needed.
abbrev sample : Parameter := ⟨4,1,1⟩
def sampleD : Input sample :=
  ⟨fun i j => decide (i.val + 1 = j.val ∨ j.val + 1 = i.val),fun _ _ => 1,
   fun _ _ => 1,fun _ => 0,fun _ => 3,fun _ => 1,fun _ => 2,fun _ => 2,
   fun _ => 1,2,100,1,1,1,1⟩
def sampleX : Plan sample :=
  ⟨fun i j _ => decide (i.val+1 = j.val),fun i j _ _ => decide (i.val = 1 ∧ j.val = 2),
   fun i _ => i.val,fun i _ => if i.val = 2 then 1 else 0,fun _ _ => 0,
   fun _ _ _ => 0,fun i j _ => if i.val + 1 = j.val ∨ j.val + 1 = i.val
    then max i.val j.val else 0,
   fun _ _ _ _ => false,fun _ _ => true,fun _ _ => 1⟩
theorem legalData : (model sample).accepts sampleD := by
  norm_num [model,sample,sampleD,N,K,R,Fin.forall_fin_succ,Fin.val_succ]
theorem submittedPlan : (submitted sample).feasible sampleD sampleX := by
  dsimp only [submitted,sample,sampleD,sampleX]
  norm_num [N,K,R,Fin.forall_fin_succ,Fin.val_succ,Fin.sum_univ_succ,Fin.sum_univ_zero,
    show (3:Fin 4).val = 3 by decide,show (2:Fin 3).succ = 3 by decide]

-- Even erasing the passenger's pickup node time, the other observations
-- force a strictly later passenger delivery in the reference model.
theorem impossible (x : Plan sample) (hx : (model sample).feasible sampleD x)
    (c : x.carries 1 2 0 0 = true) (t : x.vehicleTime 1 0 = 1)
    (f : x.passengerTime 2 0 = 1) : False := by
  have pick := (hx.1.2.1 0).1
  have v := hx.2.1.2.2.2.2 0 0
  have start := hx.2.1.2.2.2.1 0
  have dest := (hx.1.2.2 1 2 (by decide)).2 0
  simp only [K, sample,Fin.sum_univ_one,sampleD] at pick v start dest
  rw [pick] at v
  have lower := v.2.2.2.2
  rw [t] at lower
  have time := dest.2
  norm_num [rode,sampleD,c,bit,f] at time
  linarith
theorem separation : ¬ ∀ p, Equivalent (model p) (submitted p) := by
  intro h
  refine candOnly (a:=model sample) (b:=submitted sample) sampleD sampleX legalData submittedPlan ?_ (h sample)
  rintro ⟨y,hy,hp,_⟩
  change y = sampleX at hp
  subst y
  exact impossible sampleX hy (by decide) (by norm_num [sampleX]) (by norm_num [sampleX])
end
end PickupClock
#print axioms PickupClock.legalData
#print axioms PickupClock.submittedPlan
#print axioms PickupClock.impossible
#print axioms PickupClock.separation
