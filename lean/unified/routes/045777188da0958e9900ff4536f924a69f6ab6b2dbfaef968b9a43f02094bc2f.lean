import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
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
open scoped BigOperators
namespace RankCost
variable {p : GParam}
/-- Domain of the actual finite rank sum and conditional beta ratios.
No extension by rounding the mean or assigning a cost to a null event. -/
def definedAt (d : GInput p) (x : GPlan p) : Prop :=
  ∀ t i, (∃ k : Nat, d.volume i * x.demand t i = (↑(k+1) : ℝ)) ∧ 0 < x.radius t i

theorem price (d : GInput p) (x : GPlan p) :
    (gold p).value d x = (submitted p).value d x := by
  simp only [gold,submitted,WholeReference.model]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl; intro i _; ring
  · apply congrArg d.integrate
    funext t
    apply Finset.sum_congr rfl; intro i _; ring

theorem convert (d : GInput p) (ha : (gold p).accepts d) (x : GPlan p) :
    ((gold p).feasible d x ∧ definedAt d x) ↔ (submitted p).feasible d x := by
  have pos (t : p.Time) (i : Fin p.nZone) :
      0 < d.arrivals t i * d.volume i :=
    mul_pos (ha.2.2.2 t i).1 (ha.2.2.1 i).1
  constructor
  · rintro ⟨⟨init,diff,bounds,dyn⟩,dom⟩
    refine ⟨?_,?_,init,?_,?_,fun t i => (dom t i).2,diff,?_,?_⟩
    · intro t i
      obtain ⟨_,_,lo,hi,r,s⟩ := bounds t i
      exact ⟨lt_of_lt_of_le (div_pos one_pos (pos t i)) lo,hi,r,s⟩
    · intro t i
      have l := (div_le_iff (pos t i)).mp (bounds t i).2.2.1
      rwa [mul_comm (d.volume i),mul_comm (_ * _) (x.interval t)]
    · exact fun t i => ⟨(bounds t i).1,(bounds t i).2.1⟩
    · intro t i
      obtain ⟨k,hk⟩ := (dom t i).1
      exact ⟨⟨k,hk⟩,mul_le_mul_of_nonneg_left (bounds t i).2.1 (ha.2.2.1 i).1.le⟩
    · intro t i
      simpa only [mul_comm (x.demand t i)] using dyn t i
    · intro t i
      obtain ⟨e,f⟩ := dyn t i
      exact ⟨by rw [e,f]; ring, sub_nonneg.mpr (bounds t i).2.1⟩
  · rintro ⟨bounds,interval,init,stocks,count,radius,diff,dyn,_⟩
    refine ⟨⟨init,diff,?_,?_⟩,?_⟩
    · intro t i
      refine ⟨(stocks t i).1,(stocks t i).2,(div_le_iff (pos t i)).mpr ?_,(bounds t i).2⟩
      rw [mul_comm (x.interval t),mul_comm (d.arrivals t i)]
      exact interval t i
    · intro t i
      simpa only [mul_comm (x.demand t i)] using dyn t i
    · intro t i
      obtain ⟨⟨k,hk⟩,_⟩ := count t i
      exact ⟨⟨k,hk⟩,radius t i⟩

def reference (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  {gold p with feasible := fun d x => (gold p).feasible d x ∧ definedAt d x}
end RankCost

theorem effective (p : GParam) : PlanGraph.Equivalent
    (RankCost.reference p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d h x hx => ⟨x,(RankCost.convert d h x).mp hx,rfl,(RankCost.price d x).symm⟩
  · exact fun d h x hx => ⟨x,(RankCost.convert d h x).mpr hx,rfl,RankCost.price d x⟩
end
#print axioms effective


#check effective

#check effective
