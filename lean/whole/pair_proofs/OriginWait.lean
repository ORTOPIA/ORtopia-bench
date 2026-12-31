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
namespace OriginWait
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {p : Parameter}



abbrev sample : Parameter := ⟨1,1,1,1⟩
def sampleD : Input sample :=
  ⟨fun _ => 0,fun _ => 0,fun _ => 1,fun _ => 1,fun _ => 2,fun i j => if i = j then 0 else 1,
   fun _ => true,1,10,1/10,1,1,100,10,1,1,0,60,fun _ => 1⟩
def sampleX : Decision sample :=
  ⟨⟨fun _ => true,fun _ i => decide (i.val = 1),fun _ _ _ => true,
    fun _ i _ => decide (i.val = 1),fun _ i u v => decide (i.val = 1 ∧ u ≠ v),
    fun _ i u => if i.val = 0 then 0 else Sum.elim (fun _ => 3) (fun _ => 2) u,
    fun _ _ => 0,fun _ i => if i.val = 0 then 1 else 0⟩,
   fun _ _ => false,fun _ _ => 1,fun _ i => if i.val = 0 then 1 else 8/10,
   fun _ => 8/10,fun _ i u v => if i.val = 1 ∧ u = .inr 0 ∧ v = .inl 0 then 1 else 0,fun _ => 0⟩
theorem allSum {α β : Type} (P : α ⊕ β → Prop) :
    (∀ x, P x) ↔ (∀ i, P (.inl i)) ∧ (∀ j, P (.inr j)) := by
  constructor
  · exact fun h => ⟨fun i => h (.inl i), fun j => h (.inr j)⟩
  · rintro ⟨l,r⟩ (i|j)
    · exact l i
    · exact r j
theorem legalData : (model sample).accepts sampleD := by
  refine ⟨by norm_num [sampleD],by norm_num [sampleD],by norm_num [sampleD],
    fun _ _ _ => Subsingleton.elim _ _,fun _ => by norm_num [sampleD],?_⟩
  intro i j; unfold sampleD; dsimp; split <;> norm_num
theorem witness : (model sample).feasible sampleD sampleX := by
  dsimp only [model,sample,sampleD,sampleX]
  norm_num [sampleD,sampleX,sample,Depot,Rider,Bus,Node,Trip,allSum,route,electricity,
    consecutive,energy,duration,soc,bit,Fin.forall_fin_succ,Fin.sum_univ_two,Fin.sum_univ_one,
    Fintype.sum_sum_type,Fin.val_succ,Sum.elim]
  all_goals decide
theorem fare : (model sample).value sampleD sampleX = 4 := by
  have expand (f : Trip sample → ℝ) : (∑ i, f i) = f 0 + f 1 := Fin.sum_univ_two f
  dsimp only [model]
  norm_num [expand,sampleD,sampleX,sample,Depot,Rider,Bus,Node,Trip,duration,bit,Fin.sum_univ_two,
    Fin.sum_univ_one,Fintype.sum_sum_type,Fin.val_succ,Sum.elim]

-- With a single vehicle, ride and trip, waiting at the initial depot
-- changes the actual pickup. Quantify over arbitrary auxiliary fields
-- and all other plan coordinates. Keep just the road and pickup time.
theorem impossible (y : (submitted sample).Raw sampleD)
    (h : (submitted sample).feasible sampleD y)
    (arc : y.1.arc 0 1 (.inl 0) (.inr 0) = true)
    (pickup : y.1.time 0 1 (.inr 0) = 2) : False := by
  obtain ⟨init,_,_,_,_,_,_,_,_,_,_,timing,_⟩ := h
  have a := (timing 0 0 0 0).1.1
  have e := (init 0).1 0
  have b := (init 0).2.1
  have c := (init 0).2.2.1
  rw [show (0:Fin sample.trips).succ = 1 by decide,
      show (0:Fin sample.trips).castSucc = 0 by decide,arc,pickup,e.2,b,c] at a
  norm_num [sampleD] at a
theorem separation : ¬ ∀ p, Equivalent (model p) (submitted p) := by
  intro h
  refine refOnly (a:=model sample) (b:=submitted sample) sampleD sampleX legalData witness ?_ (h sample)
  rintro ⟨y,hy,hp,_⟩
  change y.1 = sampleX.toPlan at hp
  exact impossible y hy (by rw [hp]; decide) (by rw [hp]; norm_num [sampleX,Sum.elim])
end
end OriginWait
#print axioms OriginWait.legalData
#print axioms OriginWait.witness
#print axioms OriginWait.fare
#print axioms OriginWait.impossible
#print axioms OriginWait.separation
