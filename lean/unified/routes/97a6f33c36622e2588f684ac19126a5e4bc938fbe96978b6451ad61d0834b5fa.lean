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
set_option maxHeartbeats 4400000
namespace Locker
variable {p : GParam} (d : GInput p) (x : GPlan p)
theorem non (hd : legal d) (l : Fin p.lockers) : 0 ≤ loadDemand d x l := by
  have nn (b : Bool) : 0 ≤ bit b := by cases b <;> norm_num [bit]
  apply add_nonneg
  · apply Finset.sum_nonneg
    intro k _
    split
    · exact add_nonneg (hd.2.1 k).le (Finset.sum_nonneg (fun c _ => mul_nonneg (hd.1 c).le (nn _)))
    · exact le_rfl
  · exact Finset.sum_nonneg (fun c _ => mul_nonneg (hd.1 c).le (nn _))
theorem rows (hd : legal d) : feasible d x ↔ (submitted p).feasible d x := by
  have z (b : Bool) : (if b = true then (1:ℝ) else 0) = 0 ↔ b = false := by
    cases b <;> norm_num
  dsimp only [submitted,feasible,fleetOk,loadDemand,bit]
  simp only [z,and_assoc,add_right_comm,add_comm,add_assoc,add_left_comm]
  constructor
  · rintro ⟨a,b,c,w,e,f,g,h,i,j,k,l,m,n,o,q,r,s,t⟩
    have nz := non d x hd
    simp only [loadDemand,bit,add_right_comm,add_comm,add_assoc,add_left_comm] at nz
    exact ⟨a,b,c,fun u => ⟨nz u,w u⟩,e,f,g,h,i,j,k,l,m,n,o,q,r,s,
      fun u => (t u).1,fun u => (t u).2.1,fun u => (t u).2.2.1,
      fun u => (t u).2.2.2.1,fun u => (t u).2.2.2.2.1,fun u => (t u).2.2.2.2.2.1,
      fun u => (t u).2.2.2.2.2.2⟩
  · rintro ⟨a,b,c,w,e,f,g,h,i,j,k,l,m,n,o,q,r,s,t,u,v,y,A,B,C⟩
    exact ⟨a,b,c,fun z => (w z).2,e,f,g,h,i,j,k,l,m,n,o,q,r,s,
      fun z => ⟨t z,u z,v z,y z,A z,B z,C z⟩⟩
theorem fc {n : Nat} (f : Fleet n) (c : Arcs n ℝ) (h : ∀ i, f.used i i = false ∧ f.load i i = 0) :
   (∑ i,∑ j,if i ≠ j then c i j * bit (f.used i j) else 0) = fleetCost f c := by
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : i = j
  · subst j;simp [bit,(h i).1]
  · exact if_pos e
theorem cost (h : feasible d x) : (submitted p).value d x = (gold p).value d x := by
  dsimp only [submitted,gold,WholeReference.model]
  apply congrArg₂ (· + ·)
  · apply congrArg₂ (· + ·)
    · rw [add_comm]
      exact congrArg₂ (· + ·) (fc _ d.supplyCost h.2.2.2.2.2.1.1) (fc _ d.professionalCost h.2.2.2.2.1.1)
    · exact Finset.sum_congr rfl (fun l _ => fc _ (d.localCost l) (h.2.2.2.2.2.2 l).1)
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  by_cases e : d.willing i k = true
  · exact if_pos e
  · have no : x.occasional i k ≠ true := fun y => e (h.1 i k y)
    simp [e,no,bit]
end Locker
theorem fullClaim : ∀ p, PlanGraph.Equivalent (gold p) (submitted p) := by
  intro p
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d hd x h => ⟨x,(Locker.rows d x hd).mp h,rfl,Locker.cost d x h⟩
  · exact fun d hd x h => ⟨x,(Locker.rows d x hd).mpr h,rfl,(Locker.cost d x ((Locker.rows d x hd).mpr h)).symm⟩
end
#print axioms Locker.rows
#print axioms fullClaim

theorem R13exact : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := fullClaim
#print axioms R13exact
#check R13exact
#check Locker.rows
#check fullClaim
