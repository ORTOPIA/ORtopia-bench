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
variable {p : GParam}
theorem liftZero (v : V p) : v.val = 0 ↔ v = source p :=
  ⟨fun h => Fin.ext h,fun h => by rw [h];rfl⟩
theorem nn (b : Bool) : 0 ≤ flag b := by cases b <;> norm_num [flag]
theorem unique (d : GInput p) (x : GPlan p) (k : K p) (j : C p)
    (q : (∑ l, (visited d x l j + delivered d x l j)) ≤ 1) :
    visited d x k j ≤ 1 ∧ delivered d x k j ≤ 1 := by
  have a (l : K p) : 0 ≤ visited d x l j := by
    unfold visited throughNode
    apply Finset.sum_nonneg
    intro i _
    split
    · exact nn _
    · exact le_rfl
  have b (l : K p) : 0 ≤ delivered d x l j := by
    unfold delivered
    apply Finset.sum_nonneg
    intro i _
    split
    · exact nn _
    · exact le_rfl
  have one := (Finset.single_le_sum (f := fun l => visited d x l j + delivered d x l j)
    (fun l _ => add_nonneg (a l) (b l)) (Finset.mem_univ k)).trans q
  exact ⟨(le_add_of_nonneg_right (b k)).trans one,(le_add_of_nonneg_left (a k)).trans one⟩

theorem capOne (d : GInput p) (x : GPlan p) (k : K p) (v : V p)
    (h : dispatch d x k ≤ 1) (q : ∀ j, visited d x k j ≤ 1) :
    (if v = source p ∨ v = sink p then dispatch d x k else throughNode d.head v (x.road k)) ≤ 1 := by
  split
  · exact h
  · next e =>
    have z : v.val ≠ 0 := fun he => e (.inl (Fin.ext he))
    have r : v.val ≠ p.customers+1 := fun he => e (.inr (Fin.ext he))
    let j : C p := ⟨v.val-1,by omega⟩
    have eq : v = node j := by
      apply Fin.ext
      change v.val = (v.val-1)+1
      omega
    rw [eq]
    exact q j

theorem same (d : GInput p) (hd : (gold p).accepts d) (x : GPlan p) :
    (gold p).feasible d x ↔ (submitted p).feasible d x := by
  dsimp only [gold,model,feasible,submitted]
  simp only [liftZero,sub_sub]
  constructor
  · rintro ⟨one,kRules⟩
    have stop k j := (kRules k).2.2.2.2.1 j
    have road k a := (kRules k).2.2.2.2.2.2.2.1 a
    have flow k v := (kRules k).2.2.2.2.2.2.2.2.2 v
    refine ⟨fun k => ⟨(kRules k).2.1,(kRules k).1⟩,fun k j => (stop k j).1.symm,one,
      fun k => (kRules k).2.2.2.2.2.2.1,fun k => ⟨(kRules k).2.2.1,(kRules k).2.2.2.1⟩,
      fun k => (kRules k).2.2.2.2.2.1,
      fun k j => ⟨(stop k j).2.1,(stop k j).2.2.1,(stop k j).2.2.2.2.1⟩,
      fun k j => (stop k j).2.2.2.2.2,fun k a => (road k a).1,fun k a => (road k a).2,
      fun k v => ⟨(flow k v).2.2.1,(flow k v).2.2.2.1⟩,
      fun k => (kRules k).2.2.2.2.2.2.2.2.1,fun k v => (flow k v).2.2.2.2⟩
  · rintro ⟨disp,cons,one,cap,src,bounds,arr,late,ride,road,fly,times,flow⟩
    refine ⟨one,?_⟩
    intro k
    have un (j : C p) := unique d x k j (one j)
    refine ⟨(disp k).2,(disp k).1,(src k).1,(src k).2,?_,bounds k,cap k,
      fun a => ⟨ride k a,road k a⟩,times k,?_⟩
    · intro j
      have up := mul_le_of_le_one_right hd.2.2.2.2.1 (un j).2
      exact ⟨(cons k j).symm,(arr k j).1,(arr k j).2.1,(arr k j).2.2.trans up,
        (arr k j).2.2,late k j⟩
    · intro v
      have up := capOne d x k v (disp k).2 (fun j => (un j).1)
      exact ⟨(fly k v).1.trans up,(fly k v).2.trans up,(fly k v).1,(fly k v).2,flow k v⟩

theorem fullClaim (p : GParam) : PlanGraph.Equivalent (gold p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x h
    exact ⟨x,(same d hd x).mp h,rfl,rfl⟩
  · intro d hd x h
    exact ⟨x,(same d hd x).mpr h,rfl,rfl⟩
end
#print axioms unique
#print axioms capOne
#print axioms same
#print axioms fullClaim

#check fullClaim

theorem R13exact : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := fullClaim
#print axioms R13exact
#check R13exact
#check unique
#check capOne
#check same
#check fullClaim
