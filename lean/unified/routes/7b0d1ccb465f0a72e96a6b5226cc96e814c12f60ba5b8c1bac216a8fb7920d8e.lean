import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import PlanGraph
import GraphTransfer
import Submission
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 6400
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
open WholeReference
open scoped BigOperators
namespace Intermodal
set_option maxHeartbeats 4500000
variable {p : GParam} (d : GInput p)
def pad (x : GPlan p) : GPlan p := {x with response := fun s =>
  {x.response s with transfer := fun k j => if j = d.destination k then 0 else (x.response s).transfer k j}}
def observed (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  {gold p with observe := fun d x => pad d x}
theorem fixing (x : GPlan p) (h : ∀ s k, (x.response s).transfer k (d.destination k)=0) : pad d x = x := by
  have e (s : Scenario p) :
      (fun k j => if j = d.destination k then 0 else (x.response s).transfer k j) = (x.response s).transfer := by
    funext k j
    split
    · subst j; exact (h s k).symm
    · rfl
  simp only [pad,e]
theorem balance (hd : legal d) (k : Order p) (j : Node p) (z : ℝ) :
    (if j = d.origin k then d.demand k-z else if j=d.destination k then z-d.demand k else 0) =
      (d.demand k-z)*((if j=d.origin k then 1 else 0)-(if j=d.destination k then 1 else 0)) := by
  by_cases u : j=d.origin k
  · subst j; simp [hd.2.2.2 k]
  · by_cases v : j=d.destination k <;> simp [u,v,Ne.symm (hd.2.2.2 k)] <;> ring
theorem capacity (a b f g : ℝ) :
   (1-b)*a + 1/5*a*f + 1/2*a*g = a*((1-b)+1/5*f+1/2*g) := by ring
theorem budget (f g : Bool) :
    20000*bit f+5000*bit g-1000*bit (f && g) =
      20000*bit f+5000*bit g+(4000-5000)*bit f*bit g := by
  cases f <;> cases g <;> norm_num [bit]
theorem trip (f g : Bool) (t z : ℝ) :
    bit f*t*(1+(if g then (3/10:ℝ) else 1)*z) =
    bit f*((1-bit g)*(t*(1+z))+bit g*(t*(1+(3/10)*z))) := by
  cases g <;> simp [bit] <;> ring
theorem zero (b : Bool) : bit b = 0 ↔ b = false := by cases b <;> norm_num [bit]
theorem count (x : GPlan p) (s : Scenario p) (k : Order p) :
    (∑ j, (((pad d x).response s).transfer k j:ℝ)) = transferCount d (x.response s) k := by
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j=d.destination k <;> simp [pad,h]
theorem arrives (x : GPlan p) (s : Scenario p) (k : Order p) :
    arrivalBound d s (x.response s) k =
      (∑ e, bit ((x.response s).used k e) *
        ((1-bit ((x.response s).recover e))*(d.nominalTime e*(1+d.slowdown s e))+
        bit ((x.response s).recover e)*(d.nominalTime e*(1+(3/10)*d.slowdown s e)))) +
      (∑ e, 2*bit ((x.response s).recover e)) +
      d.transferTime*(∑ j, (((pad d x).response s).transfer k j:ℝ)) := by
  rw [count]
  simp only [arrivalBound,Finset.sum_add_distrib,trip]
theorem both (hd : legal d) (x : GPlan p) :
    (gold p).feasible d x ↔ (submitted p).feasible d (pad d x) := by
  simp only [gold,WholeReference.model,responseOk,arrives,balance d hd,capacity,budget]
  constructor
  · intro h
    refine ⟨?_,fun s => (h s).2.1,fun s e => ((h s).2.2.1 e).1,
      fun s e => ⟨((h s).2.2.1 e).2.1,(h s).2.2.2.1 e⟩,
      fun s k e => ((h s).2.2.2.2.1 k e).2.2,
      fun s e => ((h s).2.2.1 e).2.2,?_,?_,?_,?_,?_,fun s => (h s).2.2.2.2.2.2.1,?_⟩
    · exact fun s k => ⟨((h s).1 k).1,((h s).1 k).2.1⟩
    · intro s k e
      obtain ⟨a,b,_⟩ := (h s).2.2.2.2.1 k e
      exact ⟨a,b⟩
    · intro s k; simp [pad]
    · intro s k j m ne
      have a := (h s).2.2.2.2.2.1 k j m ne
      dsimp only [pad];rw [if_neg ne];exact a
    · intro s k
      obtain ⟨_,_,a,_,b,_⟩ := (h s).1 k
      exact ⟨a,b⟩
    · intro s k
      obtain ⟨_,_,_,a,_,b⟩ := (h s).1 k
      exact ⟨a,b⟩
    · exact fun s e he => (zero _).mpr ((h s).2.2.2.2.2.2.2 (Fin.ext he) e)
  · rintro ⟨lost,flow,cap,fl,al,co,use,_,trans,arr,del,bud,no⟩ s
    refine ⟨?_,flow s,fun e => ⟨cap s e,(fl s e).1,co s e⟩,fun e => (fl s e).2,
      fun k e => ⟨(use s k e).1,(use s k e).2,al s k e⟩,?_,bud s,?_⟩
    · intro k
      exact ⟨(lost s k).1,(lost s k).2,(arr s k).1,(del s k).1,(arr s k).2,(del s k).2⟩
    · intro k j m ne
      have a := trans s k j m ne
      dsimp only [pad] at a;rw [if_neg ne] at a;exact a
    · exact fun he e => (zero _).mp (no s e (congrArg Fin.val he))
theorem costs (x : GPlan p) :
    (gold p).value d x = (submitted p).value d (pad d x) := by
  dsimp only [gold,WholeReference.model,submitted]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  rw [responseCost]
  simp only [count,Finset.mul_sum,Finset.sum_add_distrib]
  dsimp only [pad,bit]
  rw [Finset.sum_comm (s:=Finset.univ (α:=Order p)) (t:=Finset.univ (α:=Arc p))]
  ring
end Intermodal
open Intermodal
theorem fullClaim : ∀ p, PlanGraph.Equivalent (observed p) (submitted p) := by
  intro p
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d hd x h => ⟨pad d x,(both d hd x).mp h,rfl,(costs d x).symm⟩
  · intro d hd x h
    have eq : pad d x = x := fixing d x h.2.2.2.2.2.2.2.1
    have ok := (both d hd x).mpr (by rw [eq];exact h)
    have val := costs d x
    rw [eq] at val
    exact ⟨x,ok,eq,val⟩
end
#print axioms Intermodal.fixing
#print axioms Intermodal.both
#print axioms Intermodal.costs
#print axioms fullClaim

#check Intermodal.fixing
#check Intermodal.both
#check Intermodal.costs
#check fullClaim
