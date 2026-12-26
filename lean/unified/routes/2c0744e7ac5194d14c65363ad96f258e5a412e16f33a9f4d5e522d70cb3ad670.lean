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
namespace Routes84
def origin {p : Parameter} : Arc p → Node p
  | .inl _ => none
  | .inr (.inl a) => some (.inl a.val.1)
  | .inr (.inr a) => some (.inl a.1)
def dest {p : Parameter} : Arc p → Node p
  | .inl j => some (.inl j)
  | .inr (.inl a) => some (.inl a.val.2)
  | .inr (.inr a) => some (.inr a.2)
def bit (b : Bool) : ℝ := if b then 1 else 0
def count {p : Parameter} (f : Arc p → Bool) (criterion : Arc p → Prop) : ℝ := by
  classical
  exact ∑ a, if criterion a then bit (f a) else 0
def outgoing {p : Parameter} (f : Arc p → Bool) (i : Node p) := count f (fun a => origin a = i)
def incoming {p : Parameter} (f : Arc p → Bool) (i : Node p) := count f (fun a => dest a = i)
def inside {p : Parameter} (set : Finset (I p)) : Node p → Prop
  | some (.inl i) => i ∈ set
  | _ => False

def reference (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => 0 < p.customers ∧ 0 < p.vehicles ∧ 0 < p.scores ∧ 0 < d.capacity ∧ 0 ≤ d.scale
  feasible := fun d x =>
    (∀ i : I p, outgoing x.selected (some (.inl i)) = 1 ∧ incoming x.selected (some (.inl i)) = 1) ∧
    outgoing x.selected none = (∑ l : D p, incoming x.selected (some (.inr l))) ∧
    (∀ l : D p, incoming x.selected (some (.inr l)) ≤ 1 ∧
      outgoing (x.belongs l) none = incoming x.selected (some (.inr l)) ∧
      incoming (x.belongs l) (some (.inr l)) = incoming x.selected (some (.inr l))) ∧
    (∀ l (i : I p), incoming (x.belongs l) (some (.inl i)) = outgoing (x.belongs l) (some (.inl i))) ∧
    (∀ l a, bit (x.belongs l a) ≤ bit (x.selected a)) ∧
    -- For an integer count, count ≥ ceil(real bound) iff count ≥ real bound.
    (∀ set : Finset (I p), 2 ≤ set.card → (∑ i ∈ set, d.demand i) / d.capacity ≤
      count x.selected (fun a => inside set (origin a) ∧ ¬ inside set (dest a))) ∧
    (∀ l k : D p, k.val = l.val + 1 →
      (∑ a, bit (x.belongs k a)) ≤ (∑ a, bit (x.belongs l a))) ∧
    (∀ l t, x.score l t = (∑ a, d.coefficient t a * bit (x.belongs l a)) + d.intercept t - d.threshold ∧
      x.excess l t = max (x.score l t) 0 ∧ 0 ≤ x.excess l t) ∧
    (∀ l, d.scale / ((p.scores : ℝ)+1) * (∑ t, x.excess l t) ≤ x.risk l)
  observe := fun _ x => x
  value := fun _ x => ∑ l, x.risk l
  sense := .min

theorem wb (b : Bool) : bit b = ((if b then 1 else 0 : ℕ) : ℝ) := by cases b <;> simp [bit]
variable {p : GParam}
theorem startCount (f : Arc p → Bool) :
    outgoing f none = ∑ j, bit (f (.inl j)) := by
  simp [outgoing,count,Fintype.sum_sum_type,origin]
theorem finishCount (f : Arc p → Bool) (l : D p) :
    incoming f (some (.inr l)) = ∑ i, bit (f (.inr (.inr (i,l)))) := by
  simp [incoming,count,Fintype.sum_sum_type,Fintype.sum_prod_type,dest]
theorem inCount (f : Arc p → Bool) (i : I p) :
    incoming f (some (.inl i)) = bit (f (.inl i)) +
      ∑ a : CustomerPair p, if a.val.2 = i then bit (f (.inr (.inl a))) else 0 := by
  simp [incoming,count,Fintype.sum_sum_type,Fintype.sum_prod_type,dest]
theorem outCount (f : Arc p → Bool) (i : I p) :
    outgoing f (some (.inl i)) = (∑ l, bit (f (.inr (.inr (i,l))))) +
      ∑ a : CustomerPair p, if a.val.1 = i then bit (f (.inr (.inl a))) else 0 := by
  simp [outgoing,count,Fintype.sum_sum_type,Fintype.sum_prod_type,origin,Finset.sum_ite_irrel]
  rw [add_comm]
  congr 1
  rw [Finset.sum_comm]
  simp
theorem leaving (f : Arc p → Bool) (s : Finset (I p)) :
    count f (fun a => inside s (origin a) ∧ ¬ inside s (dest a)) =
    (∑ a : CustomerPair p, if a.val.1 ∈ s ∧ a.val.2 ∉ s then bit (f (.inr (.inl a))) else 0) +
    ∑ i, ∑ l, if i ∈ s then bit (f (.inr (.inr (i,l)))) else 0 := by
  simp only [count,Fintype.sum_sum_type,Fintype.sum_prod_type,origin,dest,inside,false_and,
    not_false_eq_true,and_true,ite_false, Finset.sum_const_zero,zero_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro a _
    split <;> rename_i h <;> simp only [h,ite_true,ite_false]
theorem filtered (s : Finset (I p)) (f : I p → ℝ) : (∑ i ∈ s, f i) =
    ∑ i, if i ∈ s then f i else 0 := by
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
end Routes84
open Routes84
set_option maxHeartbeats 4200000
theorem fullClaim : ∀ p, PlanGraph.Equivalent (gold p) (submitted p) := by
  intro p
  have both (d : GInput p) (hd : (gold p).accepts d) (x : GPlan p) :
      (gold p).feasible d x ↔ (submitted p).feasible d x := by
    change (reference p).feasible d x ↔ _
    have cap : 0 < d.capacity := hd.2.2.2.1
    simp only [reference,submitted,startCount,finishCount,inCount,outCount,leaving,
      div_le_iff cap,filtered (f:=d.demand),wb,ge_iff_le]
    norm_cast
    constructor
    · rintro ⟨deg,bal,veh,flow,link,cut,ord,sc,risk⟩
      exact ⟨fun l t => (sc l t).2.2, fun i => (deg i).symm,bal,
        fun l => (veh l).1,fun l => ⟨(veh l).2.1,(veh l).2.2.symm⟩,
        fun i l => flow l i,fun a l => link l a,cut,fun k l => ord l k,
        fun l t => (sc l t).1,fun l t => (sc l t).2.1,risk⟩
    · rintro ⟨nn,deg,bal,lim,veh,flow,link,cut,ord,sc,ex,risk⟩
      exact ⟨fun i => (deg i).symm,bal,fun l => ⟨lim l,(veh l).1,(veh l).2.symm⟩,
        fun l i => flow i l,fun l a => link a l,cut,fun l k => ord k l,
        fun l t => ⟨sc l t,ex l t,nn l t⟩,risk⟩
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d hd x hx => ⟨x,(both d hd x).mp hx,rfl,rfl⟩
  · exact fun d hd x hx => ⟨x,(both d hd x).mpr hx,rfl,rfl⟩
end
#print axioms fullClaim

#check fullClaim

theorem R13exact : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := fullClaim
#print axioms R13exact
#check R13exact
#check fullClaim
