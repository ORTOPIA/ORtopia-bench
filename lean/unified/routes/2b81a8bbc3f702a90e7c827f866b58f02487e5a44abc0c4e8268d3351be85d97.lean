import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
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

open WholeReference
open scoped BigOperators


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
  | ortopia_try 4000000 =>
    apply Pilot.Finding.equivalent
    intro p
    have ok : ∀ (d : GInput p) (x : GPlan p), (gold p).accepts d →
        ((gold p).feasible d x ↔ (submitted p).feasible d x) := by
      intro d x hd
      constructor
      · intro prices
        obtain ⟨hi,hc,m,m1,_⟩ := hd
        refine ⟨prices,rfl,fun t => ⟨rfl,?_⟩⟩
        let r := Nat.rec (motive := fun _ => ℝ) d.initial
          (fun t y => d.memory*y + (1-d.memory)*x t)
        change 0 ≤ r t ∧ r t ≤ d.ceilingPrice
        induction t with
        | zero => exact ⟨hi,hc⟩
        | succ n ih =>
          change 0 ≤ d.memory*r n + (1-d.memory)*x n ∧
            d.memory*r n + (1-d.memory)*x n ≤ d.ceilingPrice
          have b := sub_nonneg.mpr m1.le
          exact ⟨add_nonneg (mul_nonneg m ih.1) (mul_nonneg b (prices n).1),
            (add_le_add (mul_le_mul_of_nonneg_left ih.2 m)
              (mul_le_mul_of_nonneg_left (prices n).2 b)).trans_eq (by ring)⟩
      · exact fun h => h.1
    have price : ∀ (d : GInput p) (x : GPlan p), (gold p).accepts d → (gold p).feasible d x →
        (gold p).value d x = (submitted p).value d x := by
      intro d x hd hx
      obtain ⟨hi,hc,m,m1,q,q1,a,b,g,l,_,top,_⟩ := hd
      have cap := hi.trans hc
      have revenue := (le_div_iff (add_pos_of_pos_of_nonneg b l)).mp top
      let r := Nat.rec (motive := fun _ => ℝ) d.initial
        (fun t y => d.memory*y + (1-d.memory)*x t)
      have eq : ∀ n, r n = referencePrice d x n := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih =>
          change d.memory*r n + (1-d.memory)*x n = _
          rw [referencePrice,ih]
      have range : ∀ t, 0 ≤ r t ∧ r t ≤ d.ceilingPrice := by
        intro t
        induction t with
        | zero => exact ⟨hi,hc⟩
        | succ n ih =>
          change 0 ≤ d.memory*r n + (1-d.memory)*x n ∧
            d.memory*r n + (1-d.memory)*x n ≤ d.ceilingPrice
          have h := sub_nonneg.mpr m1.le
          exact ⟨add_nonneg (mul_nonneg m ih.1) (mul_nonneg h (hx n).1),
            (add_le_add (mul_le_mul_of_nonneg_left ih.2 m)
              (mul_le_mul_of_nonneg_left (hx n).2 h)).trans_eq (by ring)⟩
      have interval : ∀ t, 0 ≤ demand d (r t) (x t) ∧
          demand d (r t) (x t) ≤ d.intercept+d.gain*d.ceilingPrice := by
        intro t
        have buy : 0 ≤ x t ∧ x t ≤ d.ceilingPrice := hx t
        obtain ⟨low,high⟩ := range t
        have neg : -d.ceilingPrice ≤ min (r t - x t) 0 := le_min (by linarith) (by linarith)
        have pos : max (r t - x t) 0 ≤ d.ceilingPrice := max_le (by linarith) cap
        unfold demand
        constructor
        · linarith [mul_le_mul_of_nonneg_left neg l,mul_le_mul_of_nonneg_left buy.2 b.le,
            mul_nonneg g (le_max_right (r t - x t) 0)]
        · linarith [mul_le_mul_of_nonneg_left pos g,mul_nonneg b.le buy.1,
            mul_nonpos_of_nonneg_of_nonpos l (min_le_right (r t - x t) 0)]
      let f : ℕ → ℝ := fun t => d.discount^t * x t * demand d (r t) (x t)
      have lower : ∀ n, 0 ≤ f n := fun n =>
        mul_nonneg (mul_nonneg (pow_nonneg q _) (hx n).1) (interval n).1
      have series : Summable f := by
        apply Summable.of_nonneg_of_le lower _
          (((summable_geometric_of_lt_one q q1).mul_right d.ceilingPrice).mul_right
             (d.intercept+d.gain*d.ceilingPrice))
        intro n
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hx n).2 (pow_nonneg q n))
          (interval n).2 (interval n).1 (mul_nonneg (pow_nonneg q n) cap)
      have prefixValue : ∀ n, partialProfit d x n = ∑ t ∈ Finset.range n, f t := by
        intro n
        simp only [partialProfit,f,eq]
        exact Fin.sum_univ_eq_sum_range (fun t => d.discount^t * x t *
          demand d (referencePrice d x t) (x t)) n
      have upper : ∀ n, partialProfit d x n ≤ ∑' t, f t := by
        intro n
        rw [prefixValue]
        exact sum_le_tsum _ (fun i _ => lower i) series
      calc
        _ = ∑' t, f t := by
          change sSup (Set.range (partialProfit d x)) = _
          apply le_antisymm
          · exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨n,rfl⟩; exact upper n)
          · apply le_of_tendsto series.hasSum.tendsto_sum_nat
            apply Filter.eventually_of_forall
            intro n
            rw [← prefixValue]
            exact le_csSup ⟨_,by rintro _ ⟨m,rfl⟩; exact upper m⟩ (Set.mem_range_self _)
        _ = _ := by
          unfold submitted
          dsimp only
          apply tsum_congr
          intro n
          have wt : (if n = 0 then 1 else d.discount ^ n) = d.discount ^ n := by
            split <;> simp_all only [pow_zero]
          rw [wt]
          simp only [Real.sqrt_sq_eq_abs]
          change d.discount^n * x n * demand d (r n) (x n) = d.discount ^ n *
            (x n * (d.intercept - d.slope*x n + d.gain*((r n-x n+|r n-x n|)/2) +
              d.loss*((r n-x n-|r n-x n|)/2)))
          unfold demand
          rcases le_total 0 (r n - x n) with h|h
          · rw [max_eq_left h,min_eq_right h,abs_of_nonneg h]
            ring
          · rw [max_eq_right h,min_eq_left h,abs_of_nonpos h]
            ring
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · exact fun d hd x hx => ⟨x,(ok d x hd).mp hx,rfl,(price d x hd hx).symm⟩
    · intro d hd x hx
      have h := (ok d x hd).mpr hx
      exact ⟨x,h,rfl,price d x hd h⟩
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
