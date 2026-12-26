import PlanGraph
import InterfaceTest
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
open WholeReference
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 9800
namespace Transfer
variable {p : Parameter}
theorem arcLeTotal (f : Node p → Bool) (n : Node p) : bit (f n) ≤ ∑ t, bit (f t) := by
  exact Finset.single_le_sum (f := fun t => bit (f t)) (fun t _ => by cases u : f t <;> norm_num [bit,u]) (Finset.mem_univ n)
theorem minutes (d : Input p) (x : Decision p) (k : Bus p) (i : Trip p k) :
    Manuscript.minutes d x k i = duration d x.toPlan k i := by
  simp only [Manuscript.minutes, duration, Finset.sum_add_distrib]
theorem energyUse (d : Input p) (x : Decision p) (k : Bus p) (i : Trip p k) :
    Manuscript.useEnergy d x k i = energy d x k i := rfl

theorem slot (d : Input p) (x : Decision p) (k : Bus p) (a : Fin (p.trips k)) :
    (route d x k a.succ ∧ electricity d x k a.succ ∧ consecutive d x k a.castSucc a.succ) ↔
      Manuscript.oneTrip d x k a := by
  simp only [route, electricity, consecutive, Manuscript.oneTrip, minutes, energyUse,
    mul_comm, add_right_comm]
  constructor
  · rintro ⟨⟨u,y,nn,ban,depot,pick,cap,load,rider,ord,fin⟩,⟨ds,asoc,init,en,du,batt⟩,join,tm,arcs⟩
    refine ⟨y,u,cap,nn,ban,?_,fun h => (depot h).1,tm,ds,asoc,init,du,en,batt,join,?_,?_,ord,?_,load,rider⟩
    · intro q
      exact ⟨(pick q).2.1,(pick q).1,(pick q).2.2.1⟩
    · intro q
      exact ⟨(pick q).2.2.2.1,(pick q).2.2.2.2.2.symm⟩
    · exact fun h => ⟨(arcs h).1,(arcs h).2.1⟩
    · exact fun h q => ⟨(arcs h).2.2 q,fin q h,(depot h).2 q⟩
  · rintro ⟨y,u,cap,nn,ban,pick,depot,tm,ds,asoc,init,du,en,batt,join,deg,ends,ord,arcs,load,rider⟩
    refine ⟨⟨u,y,nn,ban,?_,?_,cap,load,rider,ord,fun q h => (arcs h q).2.1⟩,
      ⟨ds,asoc,init,en,du,batt⟩,join,tm,?_⟩
    · exact fun h => ⟨depot h,fun q => (arcs h q).2.2⟩
    · intro q
      obtain ⟨inc,out⟩ := deg q
      refine ⟨(pick q).2.1,(pick q).1,(pick q).2.2,inc,?_,out.symm⟩
      intro n
      exact ⟨(arcLeTotal (fun l => x.arc k a.succ l (.inr q)) n).trans_eq inc,
        (arcLeTotal (fun l => x.arc k a.succ (.inr q) l) n).trans_eq (out.trans inc)⟩
    · exact fun h => ⟨(ends h).1,(ends h).2,fun q => (arcs h q).1⟩

theorem both (p : Parameter) (d : Input p) (x : Decision p) :
    (model p).feasible d x ↔ (submitted p).feasible d x := by
  have aux (k : Bus p) : firstPlace d x k ↔ Manuscript.first d x k := by
    simp only [firstPlace, Manuscript.first, and_assoc, and_left_comm, and_comm]
  simp only [model, submitted, slot, aux, chargeRule, Manuscript.charging, mul_comm]
theorem cost (p : Parameter) (d : Input p) (x : Decision p) :
    (submitted p).value d x = (model p).value d x := by
  simp only [model, submitted, minutes, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
end Transfer

theorem wholeVerified : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro p
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d _ x h
    exact ⟨x,(Transfer.both p d x).mp h,rfl,Transfer.cost p d x⟩
  · intro d _ x h
    exact ⟨x,(Transfer.both p d x).mpr h,rfl,Eq.symm (Transfer.cost p d x)⟩
#print axioms wholeVerified
