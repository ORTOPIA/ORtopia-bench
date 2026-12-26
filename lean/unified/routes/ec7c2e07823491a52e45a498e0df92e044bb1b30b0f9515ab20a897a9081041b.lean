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

open scoped BigOperators
private theorem neighboring {n : Nat} (t u : Fin (n+1)) (h : t.val + 1 = u.val) :
    ∃ j : Fin n, t = j.castSucc ∧ u = j.succ := by
  refine ⟨⟨t.val, ?_⟩, rfl, Fin.ext h.symm⟩
  omega

private theorem chooseCount {n : Nat} (f : Fin n → Bool) (z : Nat) :
    ((∑ j, if f j = true then (1 : Nat) else 0) ≤ 1 ∧
     z = ∑ j, (j.val + 1) * (if f j = true then 1 else 0)) ↔
    ((∑ j, if f j = true then (1 : ℝ) else 0) ≤ 1 ∧
     (z : ℝ) = ∑ j, ((j.val : ℝ) + 1) * (if f j = true then 1 else 0)) := by
  have c (b : Bool) : ((↑(if b = true then 1 else 0 : Nat)) : ℝ) =
      (if b = true then 1 else 0) := by cases b <;> simp
  have le (a : Nat) : a ≤ 1 ↔ (a : ℝ) ≤ 1 := by simp
  have eq (a : Nat) : z = a ↔ (z : ℝ) = (a : ℝ) := by simp
  rw [le, eq]
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_one, c]

open scoped BigOperators
namespace GraphSteps

theorem accumulate {α : Type} [AddCommMonoid α] (x inc : ℕ → α) (init : α) :
    (x 0 = init ∧ ∀ t, x (t+1) = x t + inc t) ↔
    ∀ t, x t = init + ∑ j ∈ Finset.range t, inc j := by
  constructor
  · rintro ⟨start, step⟩ t
    induction t with
    | zero => simpa using start
    | succ t ih => rw [step, ih, Finset.sum_range_succ, add_assoc]
  · intro h
    constructor
    · simpa using h 0
    · intro t
      rw [h (t+1), h t, Finset.sum_range_succ, add_assoc]

theorem upto {α : Type} [AddCommMonoid α] (n : ℕ) (x inc : ℕ → α) (init : α) :
    (x 0 = init ∧ ∀ t, t < n → x (t+1) = x t + inc t) ↔
    ∀ t, t ≤ n → x t = init + ∑ j ∈ Finset.range t, inc j := by
  constructor
  · rintro ⟨start, step⟩ t ht
    induction t with
    | zero => simpa using start
    | succ t ih =>
      rw [step t ht, ih (Nat.le_of_succ_le ht), Finset.sum_range_succ, add_assoc]
  · intro h
    constructor
    · simpa using h 0 (Nat.zero_le _)
    · intro t ht
      rw [h (t+1) ht, h t (Nat.le_of_lt ht), Finset.sum_range_succ, add_assoc]

theorem leftSum {α : Type} [AddMonoid α] (l : List α) (z : α) :
    l.foldl (· + ·) z = z + l.sum := by
  induction l generalizing z with
  | nil => simp
  | cons x xs ih => simp [ih, add_assoc]

theorem rightSum {α : Type} [AddMonoid α] (l : List α) (z : α) :
    l.foldr (· + ·) z = l.sum + z := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, add_assoc]

end GraphSteps


def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 50000 =>
    apply Pilot.Finding.different
    intro h
    refine (fun (bad : ∀ q : GParam, (gold q).sense ≠ (submitted q).sense) (p : GParam) =>
      bad p ((h p).1)) ?_ ?_
    · intro q hc
      solve | cases hc
    · first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 0 | exact default | rfl | decide) | (constructor <;> (first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 0 | exact default | rfl | decide) | (constructor <;> (first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default))))
  | ortopia_try 6000000 =>
    apply Pilot.Finding.equivalent
    intro p
    refine ⟨rfl, ?_⟩
    intro d _ y v
    have transfer (x : GPlan p) : (gold p).feasible d x ↔ (submitted p).feasible d x := by
      simp only [gold, WholeReference.model, submitted]
      have guard : True := trivial
      ortopia_open guard [positiveState, evolution, bit, number]
      simp only [Nat.cast_sum, Nat.cast_add, Nat.cast_one, div_eq_mul_inv, one_mul,
        mul_comm, mul_left_comm, mul_assoc]
      constructor
      · rintro ⟨⟨init, pos, steps⟩, ex, total, cap, loc⟩
        have upd (t : Fin p.horizon) := steps t.castSucc t.succ rfl
        refine ⟨?_, ⟨ex, total⟩, ?_, cap, ?_, ?_, ?_, ?_, ?_, ?_, pos, init,
          fun t => (upd t).1, fun t => (upd t).2.1, fun t => (upd t).2.2.1,
          fun t => (upd t).2.2.2.1, fun t => (upd t).2.2.2.2.1, fun t => (upd t).2.2.2.2.2⟩
        · intro i
          obtain ⟨a,b,c,_⟩ := loc i
          exact ⟨⟨a,c⟩,b⟩
        · intro i t
          obtain ⟨_,_,_,_,_,_,_,_,_,_,q⟩ := loc i
          exact ⟨(q t).1, (q t).2.1, (q t).2.2.1⟩
        · intro i t
          obtain ⟨_,_,_,_,_,_,_,_,_,q,_⟩ := loc i
          exact q t.castSucc t.succ rfl
        · intro i
          obtain ⟨_,_,_,_,_,actual,count,_⟩ := loc i
          apply (chooseCount (x.choose i) (x.facilities i)).mpr
          exact ⟨count, by simpa only [mul_comm, mul_left_comm, mul_assoc] using actual⟩
        · intro i
          obtain ⟨_,_,_,a,b,_,_,c,_⟩ := loc i
          exact ⟨⟨a,b⟩,c⟩
        · intro i j
          obtain ⟨_,_,_,_,_,_,_,_,q,_⟩ := loc i
          obtain ⟨a,b,rest⟩ := q j
          cases e : x.choose i j <;> simp [e] at rest ⊢ <;> exact ⟨⟨a,b⟩,rest⟩
        · intro i t
          obtain ⟨_,_,_,_,_,_,_,_,_,_,q⟩ := loc i
          exact ⟨(q t).2.2.2.1, (q t).2.2.2.2.1⟩
        · intro i t
          obtain ⟨_,_,_,_,_,_,_,_,_,_,q⟩ := loc i
          simpa only [ge_iff_le, add_comm] using (q t).2.2.2.2.2
      · rintro ⟨fac,⟨ex,total⟩,bgt,cap,dc,choose,recip,links,minimum,bounds,pos,init,s1,s2,s3,s4,s5,s6⟩
        refine ⟨⟨init,pos,?_⟩, ex, total, cap, ?_⟩
        · intro t u h
          obtain ⟨j,rfl,rfl⟩ := neighboring t u h
          exact ⟨s1 j,s2 j,s3 j,s4 j,s5 j,s6 j⟩
        · intro i
          obtain ⟨⟨a,c⟩,b⟩ := fac i
          obtain ⟨⟨lower,upper⟩,sum⟩ := recip i
          obtain ⟨count,actual⟩ := (chooseCount (x.choose i) (x.facilities i)).mp (choose i)
          refine ⟨a,b,c,lower,upper,?_,count,sum,?_,?_,?_⟩
          · simpa only [mul_comm, mul_left_comm, mul_assoc] using actual
          · intro j
            obtain ⟨⟨l,h⟩,rest⟩ := links i j
            cases e : x.choose i j <;> simp [e] at rest ⊢ <;> exact ⟨l,h,rest⟩
          · intro t u h
            obtain ⟨j,rfl,rfl⟩ := neighboring t u h
            exact dc i j
          · intro t
            obtain ⟨l,m,h⟩ := bgt i t
            refine ⟨l,m,h,(minimum i t).1,(minimum i t).2,?_⟩
            simpa only [ge_iff_le, add_comm] using bounds i t
    constructor
    · rintro ⟨x,hx,hp,hv⟩
      exact ⟨x,(transfer x).mp hx,hp,hv⟩
    · rintro ⟨x,hx,hp,hv⟩
      exact ⟨x,(transfer x).mpr hx,hp,hv⟩
  | ortopia_try 1500000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · intro d hd x hx
      first
      | ortopia_try 250000 => (refine ⟨x, ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
      | ortopia_try 250000 => (refine ⟨(x, 0), ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
      | ortopia_try 250000 => (refine ⟨(x, ()), ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
      | ortopia_try 250000 => (refine ⟨(x, false), ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
      | ortopia_try 250000 => (refine ⟨(x, default), ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
      | ortopia_try 250000 => (refine ⟨x.1, ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
      | ortopia_try 250000 => (refine ⟨x.2, ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
    · intro d hd x hx
      first
      | ortopia_try 250000 => (refine ⟨x, ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
      | ortopia_try 250000 => (refine ⟨x.1, ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
      | ortopia_try 250000 => (refine ⟨x.2, ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
      | ortopia_try 250000 => (refine ⟨(x, 0), ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
      | ortopia_try 250000 => (refine ⟨(x, ()), ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
      | ortopia_try 250000 => (refine ⟨(x, false), ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
      | ortopia_try 250000 => (refine ⟨(x, default), ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
  | ortopia_try 120000 =>
    apply Pilot.Finding.equivalent
    intro p
    refine ⟨rfl, ?_⟩
    · intro d hd y v
      solve
      | rfl
      | ortopia_try 80000 => (simp only [PlanGraph.Reachable, gold, submitted, WholeReference.model, exists_prop, exists_and_left])
      | simp only [gold, submitted, WholeReference.model] at hd
        simp [PlanGraph.Reachable, gold, submitted, WholeReference.model, hd]
  | ortopia_try 660000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · intro d hd x hx
      refine ⟨x, ?_, ?_, ?_⟩
      all_goals
        solve
        | rfl
        | assumption
        | ortopia_try 140000 =>
          simp only [gold, submitted, WholeReference.model, GraphSteps.accumulate, GraphSteps.upto, GraphSteps.leftSum, GraphSteps.rightSum, and_true, true_and, and_self, forall_and, Prod.mk.injEq, exists_prop, exists_and_left, exists_and_right, exists_eq_left, exists_eq_right, Finset.sum_filter, Fintype.sum_ite_eq, Fintype.sum_ite_eq', Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, Finset.sum_const_zero, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul, Nat.cast_sum, mul_ite, ite_mul, Bool.and_eq_true, ite_not, ite_and, ite_true, ite_false, ite_self, one_mul, mul_one, zero_mul, mul_zero, zero_add, add_zero, abs_le, Real.sqrt_le_iff, Fin.val_last, Fin.val_succ, sub_le_iff_le_add, le_sub_iff_add_le, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm] at hx ⊢
          all_goals first | rfl | assumption | ortopia_from hx | ac_rfl | ring
        | ortopia_try 90000 =>
          simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, forall_and, Prod.mk.injEq, exists_prop, exists_and_left, exists_and_right, exists_eq_left, exists_eq_right, Finset.sum_comm, Finset.sum_range_succ] at hx hd ⊢
          all_goals
            have facts := And.intro hx hd
            first | ortopia_from facts | rfl | ring | linarith
    · intro d hd x hx
      refine ⟨x, ?_, ?_, ?_⟩
      all_goals
        solve
        | rfl
        | assumption
        | ortopia_try 140000 =>
          simp only [gold, submitted, WholeReference.model, GraphSteps.accumulate, GraphSteps.upto, GraphSteps.leftSum, GraphSteps.rightSum, and_true, true_and, and_self, forall_and, Prod.mk.injEq, exists_prop, exists_and_left, exists_and_right, exists_eq_left, exists_eq_right, Finset.sum_filter, Fintype.sum_ite_eq, Fintype.sum_ite_eq', Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, Finset.sum_const_zero, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul, Nat.cast_sum, mul_ite, ite_mul, Bool.and_eq_true, ite_not, ite_and, ite_true, ite_false, ite_self, one_mul, mul_one, zero_mul, mul_zero, zero_add, add_zero, abs_le, Real.sqrt_le_iff, Fin.val_last, Fin.val_succ, sub_le_iff_le_add, le_sub_iff_add_le, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm] at hx ⊢
          all_goals first | rfl | assumption | ortopia_from hx | ac_rfl | ring
        | ortopia_try 90000 =>
          simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, forall_and, Prod.mk.injEq, exists_prop, exists_and_left, exists_and_right, exists_eq_left, exists_eq_right, Finset.sum_comm, Finset.sum_range_succ] at hx hd ⊢
          all_goals
            have facts := And.intro hx hd
            first | ortopia_from facts | rfl | ring | linarith
  | ortopia_try 180000 =>
    apply Pilot.Finding.equivalent
    intro p
    refine ⟨rfl, ?_⟩
    intro d hd plan value
    simp only [PlanGraph.Reachable, gold, submitted, WholeReference.model, GraphSteps.accumulate, GraphSteps.upto, GraphSteps.leftSum, GraphSteps.rightSum, Prod.exists, and_assoc, and_true, true_and, and_self, forall_and, Prod.mk.injEq, exists_prop, exists_and_left, exists_and_right, exists_eq_left, exists_eq_right]
    all_goals
      first
      | rfl
      | (constructor <;> intro h <;> ortopia_from h)
      | (simp only [Classical.skolem, Prod.exists, and_assoc, and_true, true_and, and_self, forall_and, Prod.mk.injEq, exists_prop, exists_and_left, exists_and_right, exists_eq_left, exists_eq_right, Finset.sum_filter, Fintype.sum_ite_eq, Fintype.sum_ite_eq', Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, Finset.sum_const_zero, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul, Nat.cast_sum, mul_ite, ite_mul, Bool.and_eq_true, ite_not, ite_and, ite_true, ite_false, ite_self, one_mul, mul_one, zero_mul, mul_zero, zero_add, add_zero, abs_le, Real.sqrt_le_iff, Fin.val_last, Fin.val_succ, sub_le_iff_le_add, le_sub_iff_add_le, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm] <;>
          first | rfl | (constructor <;> intro h <;> ortopia_from h))
  | ortopia_try 250000 =>
    apply Pilot.Finding.different
    intro h
    refine (fun (p : GParam) (d : GInput p) (x : (gold p).Raw d)
      (hi : (gold p).accepts d) (hx : (gold p).feasible d x)
      (hn : ¬ PlanGraph.Reachable (submitted p) d ((gold p).observe d x) ((gold p).value d x)) =>
      PlanGraph.refOnly (a := gold p) (b := submitted p) d x hi hx hn (h p)) ?_ ?_ ?_ ?_ ?_ ?_
    · first | exact 1 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 1 | exact default | rfl | decide) | (constructor <;> (first | exact 1 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 1 | exact default | rfl | decide) | (constructor <;> (first | exact 1 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default))))
    · first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 0 | exact default | rfl | decide) | (constructor <;> (first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 0 | exact default | rfl | decide) | (constructor <;> (first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default))))
    · try dsimp only [gold, submitted, WholeReference.model]
      first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 0 | exact default | rfl | decide) | (constructor <;> (first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 0 | exact default | rfl | decide) | (constructor <;> (first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default))))
    · solve | trivial | simp [gold, submitted, WholeReference.model] | decide
    · solve | trivial | simp [gold, submitted, WholeReference.model] | decide
    · rintro ⟨y, hy, hplan, hv⟩
      dsimp only [gold, submitted, WholeReference.model] at hplan hv
      try subst y
      solve | contradiction | simp [gold, submitted, WholeReference.model] at hv hy
  | ortopia_try 250000 =>
    apply Pilot.Finding.different
    intro h
    refine (fun (p : GParam) (d : GInput p) (x : (submitted p).Raw d)
      (hi : (gold p).accepts d) (hx : (submitted p).feasible d x)
      (hn : ¬ PlanGraph.Reachable (gold p) d ((submitted p).observe d x) ((submitted p).value d x)) =>
      PlanGraph.candOnly (a := gold p) (b := submitted p) d x hi hx hn (h p)) ?_ ?_ ?_ ?_ ?_ ?_
    · first | exact 1 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 1 | exact default | rfl | decide) | (constructor <;> (first | exact 1 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 1 | exact default | rfl | decide) | (constructor <;> (first | exact 1 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default))))
    · first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 0 | exact default | rfl | decide) | (constructor <;> (first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 0 | exact default | rfl | decide) | (constructor <;> (first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default))))
    · try dsimp only [gold, submitted, WholeReference.model]
      first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 0 | exact default | rfl | decide) | (constructor <;> (first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 0 | exact default | rfl | decide) | (constructor <;> (first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default))))
    · solve | trivial | simp [gold, submitted, WholeReference.model] | decide
    · solve | trivial | simp [gold, submitted, WholeReference.model] | decide
    · rintro ⟨y, hy, hplan, hv⟩
      dsimp only [gold, submitted, WholeReference.model] at hplan hv
      try subst y
      solve | contradiction | simp [gold, submitted, WholeReference.model] at hv hy
  | exact .unknown
end
#print axioms finding
#reduce finding.status

theorem wholeVerified : ∀ p, PlanGraph.Equivalent (gold p) (submitted p) := finding.proved rfl
#print axioms wholeVerified

#check wholeVerified

theorem R13exact : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := wholeVerified
#print axioms R13exact
#check R13exact
#check finding
#check wholeVerified
