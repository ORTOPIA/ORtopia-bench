import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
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
namespace OrtopiaOpen
open Lean Meta Elab Tactic
private def expandSelected (target : Expr) (ids : List String) : MetaM Expr :=
  Meta.transform target (pre := fun e => do
    if let .const c _ := e.getAppFn then
      if let some user := privateToUserName? c then
        if ids.contains user.toString then
          if let some v ← unfoldDefinition? e then return .visit v
    return .continue)
elab "ortopia_open " id:ident " [" ns:ident,* "]" : tactic => withMainContext do
  let names := ns.getElems.toList.map fun i =>
    if i.getId.isAtomic then "WholeReference." ++ i.getId.toString else i.getId.toString
  let localId ← getFVarId id
  let typ ← inferType (mkFVar localId)
  let g ← (← getMainGoal).changeLocalDecl localId (← expandSelected typ names)
  let g ← g.withContext do g.change (← expandSelected (← g.getType) names)
  replaceMainGoal [g]
end OrtopiaOpen



/- Decompose a proof into usable facts. Reassemble the target as a proof term,
   without rewriting the whole model by associativity and commutativity. -/
theorem fullClaim : (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  intro p
  have root (z : ℝ) :
      (if h : ∃ t : ℝ, 0 ≤ t ∧ t*t = z then Classical.choose h else 0) = Real.sqrt z := by
    by_cases h : ∃ t : ℝ, 0 ≤ t ∧ t*t = z
    · rw [dif_pos h]
      obtain ⟨ha, hb⟩ := Classical.choose_spec h
      exact (Real.sqrt_mul_self ha).symm.trans (congrArg Real.sqrt hb)
    · rw [dif_neg h]
      exact (Real.sqrt_eq_zero_of_nonpos (le_of_not_ge (fun hp : 0 ≤ z =>
        h ⟨Real.sqrt z, Real.sqrt_nonneg _, Real.mul_self_sqrt hp⟩))).symm

  have batch (h : 0 < p.batchSize) (i j : ℕ) :
      i / p.batchSize = j ↔ j * p.batchSize ≤ i ∧ i < (j+1)*p.batchSize := by
    rw [← Nat.le_div_iff_mul_le h, ← Nat.div_lt_iff_lt_mul h]
    omega
  have valueTransfer (d : GInput p) (hd : (gold p).accepts d) (x : GPlan p)
      (hx : (gold p).feasible d x) : (gold p).value d x = (submitted p).value d x := by
    simp only [div_one, mul_one, one_mul, add_zero, zero_add, sub_zero, zero_mul, mul_zero, zero_div, ge_iff_le, gt_iff_lt, not_lt, not_le, neg_neg, not_not, Nat.cast_zero, Nat.cast_one, and_true, true_and, false_or, or_false, and_self, or_self, ite_true, ite_false, gold,WholeReference.model,submitted]
    ortopia_open hx [service,travel,inBatch,total,root]
    simp only [batch hd.2.2.1,root,Finset.sum_filter,pow_two,Nat.cast_add,Nat.cast_one, div_one] <;> first | rfl | ring

  have same (d : GInput p) (hd : (gold p).accepts d) (x : GPlan p) :
      (gold p).feasible d x ↔ (submitted p).feasible d x := by
    have dn := hd.1
    have bn := hd.2.2.1
    have win (j n : Nat) :
        ((j * p.batchSize ≤ n ∧ n < (j+1)*p.batchSize) ∧ n ≠ j*p.batchSize) ↔
        ((j * p.batchSize ≤ n ∧ n < (j+1)*p.batchSize) ∧ j*p.batchSize < n) := by omega
    have intLo (i j n : Nat) (hi : i ≤ j / p.drivers) :
        ((↑(j+1:Nat) - ↑(i*p.drivers:Nat) : ℤ) * p.batchSize ≤ (n:ℤ)) ↔
         (j+1-i*p.drivers)*p.batchSize ≤ n := by
      have a := (Nat.le_div_iff_mul_le dn).mp hi
      rw [← Int.ofNat_sub (show i*p.drivers ≤ j+1 by omega)]
      exact_mod_cast Iff.rfl
    have chain (i j n : Nat) (hi : i ≤ j / p.drivers) :
        (∃ k : Fin (i+1), (↑j - ↑(k.val*p.drivers:Nat) : ℤ)*p.batchSize ≤ n ∧
          (n:ℤ) < (↑j - ↑(k.val*p.drivers:Nat) + 1:ℤ)*p.batchSize) ↔
        (∃ k : Nat, k ≤ i ∧ n / p.batchSize + k * p.drivers = j) := by
      have xk (k : Fin (i+1)) :
          ((↑j - ↑(k.val*p.drivers:Nat) : ℤ)*p.batchSize ≤ n ∧
          (n:ℤ) < (↑j - ↑(k.val*p.drivers:Nat) + 1:ℤ)*p.batchSize) ↔
          n / p.batchSize + k.val * p.drivers = j := by
        have l := (Nat.le_div_iff_mul_le dn).mp (le_trans (show k.val ≤ i by omega) hi)
        rw [← Int.ofNat_sub l,show n / p.batchSize+k.val*p.drivers = j ↔ n/p.batchSize = j-k.val*p.drivers by omega,batch bn]
        norm_cast
      simp only [xk]
      constructor
      · rintro ⟨k,h⟩
        exact ⟨k,k.isLt |> Nat.le_of_lt_succ,h⟩
      · rintro ⟨k,h,g⟩
        exact ⟨⟨k,Nat.lt_succ_of_le h⟩,g⟩
    have total (i j : Nat) (f : Batch p → ℝ) :
        (∑ k : Fin (i+1), ∑ u : Batch p, if (u.val:ℤ) = (j:ℤ) - ↑(k.val*p.drivers:Nat) then f u else 0)
        = ∑ u : Batch p, if (∃ k : Nat, k ≤ i ∧ u.val + k*p.drivers = j) then f u else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      split
      · next h =>
        obtain ⟨k,b,e⟩ := h
        let k' : Fin (i+1) := ⟨k, Nat.lt_succ_of_le b⟩
        rw [Finset.sum_eq_single k']
        · exact if_pos (by dsimp [k']; omega)
        · intro a _ ha
          apply if_neg
          intro eq
          have same : a.val * p.drivers = k * p.drivers := by omega
          exact ha (Fin.ext (Nat.eq_of_mul_eq_mul_right dn same))
        · simp
      · next h =>
        apply Finset.sum_eq_zero
        intro a _
        apply if_neg
        intro eq
        exact h ⟨a,by omega,by omega⟩
    have trv : True := trivial
    dsimp only [gold,WholeReference.model,submitted]
    ortopia_open trv [service,arrival,travel,inBatch,onChain,utilization,total,root]
    simp only [ge_iff_le,gt_iff_lt,and_imp,root,Finset.sum_filter,pow_two, Nat.cast_add (m:=p.batchSize),Nat.cast_one, div_one, one_mul,neg_one_mul]
    apply Iff.intro
    · rintro ⟨A,B,C,D,S⟩
      refine ⟨S,?_,?_,?_,?_⟩
      · rw [mul_comm x.share]; exact C
      · rw [mul_comm x.share]; exact D
      · intro j
        simpa only [batch bn,win] using A j
      · intro j i lo hi
        simp only [fun n => intLo i j.val n hi,fun n => chain i j.val n hi,total]
        convert B j i lo hi using 1
        congr 12 <;> first | rfl | apply Subsingleton.elim | (funext z; split <;> rename_i hh <;> simp only [hh,ite_true,ite_false])
    · rintro ⟨S,C,D,A,B⟩
      refine ⟨?_,?_,?_,?_,S⟩
      · intro j
        simpa only [batch bn,win] using A j
      · intro j i lo hi
        have u := B j i lo hi
        simp only [fun n => intLo i j.val n hi,fun n => chain i j.val n hi,total] at u
        convert u using 1
        congr 12 <;> first | rfl | apply Subsingleton.elim | (funext z; split <;> rename_i hh <;> simp only [hh,ite_true,ite_false])
      · rw [mul_comm x.share] at C;exact C
      · rw [mul_comm x.share] at D;exact D
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d hd x hx => ⟨x,(same d hd x).mp hx,rfl,(valueTransfer d hd x hx).symm⟩
  · intro d hd x hx
    have h := (same d hd x).mpr hx
    exact ⟨x,h,rfl,valueTransfer d hd x h⟩
end
#print axioms fullClaim


#check fullClaim

theorem R13exact : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := fullClaim
#print axioms R13exact
#check R13exact
#check fullClaim
