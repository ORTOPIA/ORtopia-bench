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
set_option maxHeartbeats 2200000
theorem restricted (P : Prop) [Decidable P] (a : ℝ) :
    (if P then 0 ≤ a else a = 0) ↔ 0 ≤ a ∧ (¬P → a=0) := by
  by_cases pp : P
  · simp [pp]
  · simp only [pp,if_neg,not_false_eq_true,true_implies]
    exact ⟨fun h => ⟨le_of_eq h.symm,h⟩,And.right⟩
theorem filtered322 {α : Type} [Fintype α] [DecidableEq α] (s : Finset α) (f : α → ℝ) :
    (∑ i, if i ∈ s then f i else 0) = ∑ i ∈ s, f i := by
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
theorem fullClaim : ∀ p, PlanGraph.Equivalent (gold p) (submitted p) := by
  intro p
  have both (d : GInput p) (hd : (gold p).accepts d) (x : GPlan p) :
      (gold p).feasible d x ↔ (submitted p).feasible d x := by
    have diag (i j : Node p) : (¬d.arc i j=true ∨ i=j) ↔ d.arc i j=false := by
      by_cases h : i=j
      · subst j
        simp [show d.arc i i=false from hd i]
      · cases ha : d.arc i j <;> simp [h]
    have limit (v : Vehicle p) :
        ((∑ i, if i ∈ d.sources ∨ i ∈ d.hospitals then ∑ j, x.traversals v i j else 0 : ℕ) : ℝ) =
        ∑ i ∈ d.sources ∪ d.hospitals, ∑ j, (x.traversals v i j : ℝ) := by
      simp only [← Finset.mem_union, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter,Nat.cast_sum]
    have maxZero (a : ℝ) : max 0 a = max a 0 := max_comm _ _
    simp only [gold,WholeReference.model,feasible,submitted,ge_iff_le,diag,restricted,
      limit,netGoods,netPatients,neg_sub,filtered322,maxZero,Nat.cast_sum]
    constructor
    · rintro ⟨non,void,un,miss,bal,src,hosp,stock,total,cap,cons,dep⟩
      exact ⟨⟨non,fun a i => ⟨(un a i).1,(un a i).2.1⟩,miss,fun a i => (un a i).2.2⟩,
        fun i j h => ⟨(void i j h).1,(void i j h).2.1⟩,
        fun i j v h => (void i j (by cases eq : d.arc i j; rfl; exact (h eq).elim)).2.2 v,
        fun a i h => (bal i h).1 a, fun i h => (bal i h).2,fun a i h => src i h a,
        fun a => (stock a).2,hosp,fun a => (stock a).1,total,
        fun i j h => (cap i j h).1,fun i j h => (cap i j h).2,
        fun i v h => cons v i h,dep⟩
    · rintro ⟨⟨non,un,miss,left⟩,void,road,need,casualties,src,supply,hosp,stock,total,fc,pc,cons,dep⟩
      exact ⟨non,fun i j h => ⟨(void i j h).1,(void i j h).2,fun v => road i j v (by simp [h])⟩,
        fun a i => ⟨(un a i).1,(un a i).2,left a i⟩,miss,
        fun i h => ⟨fun a => need a i h,casualties i h⟩,fun i h a => src a i h,hosp,
        fun a => ⟨stock a,supply a⟩,total,fun i j h => ⟨fc i j h,pc i j h⟩,
        fun v i h => cons i v h,dep⟩
  have val (d : GInput p) (x : GPlan p) (h : (gold p).feasible d x) :
      (gold p).value d x = (submitted p).value d x := by
    dsimp only [gold,WholeReference.model,submitted]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    cases e : d.arc i j
    · simp [show ∀ v, x.traversals v i j = 0 from (h.2.1 i j e).2.2]
    · simp
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d hd x hx => ⟨x,(both d hd x).mp hx,rfl,(val d x hx).symm⟩
  · intro d hd x hx
    have h := (both d hd x).mpr hx
    exact ⟨x,h,rfl,val d x h⟩
end
#print axioms fullClaim

#check fullClaim

theorem R13exact : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := fullClaim
#print axioms R13exact
#check R13exact
#check fullClaim
