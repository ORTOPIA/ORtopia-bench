import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
open scoped BigOperators
noncomputable section
namespace Search503

-- samples and exact. Both jitter terms are included, even when the first line was skipped.
theorem deadline (e M : ℕ) (x : ℝ) (h : 0 ≤ x) (h' : x ≤ 1/4) :
    ((e:ℝ)+x ≤ (M:ℝ)+1/2 ↔ e ≤ M) := by
  constructor
  · intro h₁
    by_contra h₂
    have h₃ : (M:ℝ) + 1 ≤ (e:ℝ) := by exact_mod_cast (show M+1 ≤ e by omega)
    linarith
  · intro h₁
    have h₂ : (e:ℝ) ≤ M := by exact_mod_cast h₁
    linarith

def cost (a : Bool) (s : Fin 4) : ℕ :=
  if a then s.val + 4 else if s.val < 2 then s.val + 2 else s.val + 7
structure Data where
  M : ℕ
  next : ℕ → ℕ → Bool → ℕ
  weight : ℕ → ℕ → Bool → Fin 4 → ℕ
  total : ∀ k j a, (∑ s, weight k j a s) = 32

variable (d : Data)
-- reachable is equality by recursion, not a free containing set.
def reach : ℕ → ℕ → ℕ → Prop
  | 0,j,e => j = 0 ∧ e = 0
  | k+1,j,e => ∃ i t a s, reach k i t ∧ 0 < d.weight k i a s ∧
    d.next k i a = j ∧ t+cost a s = e ∧ e ≤ d.M

theorem reach_bound (k j e : ℕ) (h : reach d k j e) :
    2*k ≤ e ∧ e ≤ d.M := by
  induction k generalizing j e with
  | zero =>
    simp [reach] at h
    simp [h.2]
  | succ k ih =>
    rw [reach] at h
    obtain ⟨i,t,a,s,h,_,_,he,hm⟩ := h
    have ht := (ih i t h).1
    have hs : 2 ≤ cost a s := by
      unfold cost
      split
      · omega
      · split <;> omega
    exact ⟨by omega,hm⟩

-- terminal and optimal. n is layers left, k is the current layer.
def avg (k j : ℕ) (a : Bool) (v : Fin 4 → ℝ) : ℝ :=
  ∑ s, ((d.weight k j a s : ℝ)/32) * v s
def value : ℕ → ℕ → ℕ → ℕ → ℝ
  | 0,_,_,e => if e ≤ d.M then 1 else 0
  | n+1,k,j,e =>
    max (avg d k j false (fun s => value n (k+1) (d.next k j false) (e+cost false s)))
        (avg d k j true (fun s => value n (k+1) (d.next k j true) (e+cost true s)))

-- The choice can depend on the history. After splitting by choice and by outcome,
-- the conditional continuation can be different for every pair. Leftover mass skips both.
inductive Hist : ℕ → ℕ → ℕ → ℕ → ℝ → Prop
  | terminal (k j e) : Hist 0 k j e (if e ≤ d.M then 1 else 0)
  | step (n k j e : ℕ) (p q : ℝ) (v : Bool → Fin 4 → ℝ)
      (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q ≤ 1)
      (cont : ∀ a s, Hist n (k+1) (d.next k j a) (e+cost a s) (v a s)) :
      Hist (n+1) k j e (p*avg d k j false (v false) + q*avg d k j true (v true))

theorem domination {n k j e v} (h : Hist d n k j e v) :
    0 ≤ v ∧ v ≤ value d n k j e := by
  induction h with
  | terminal k j e =>
    rw [value]
    split <;> norm_num
  | step n k j e p q v hp hq hs cont ih =>
    let w := fun a s => value d n (k+1) (d.next k j a) (e+cost a s)
    have aux (a : Bool) : 0 ≤ avg d k j a (v a) ∧
        avg d k j a (v a) ≤ avg d k j a (w a) := by
      constructor
      · exact Finset.sum_nonneg fun s _ => mul_nonneg
          (div_nonneg (Nat.cast_nonneg _) (by norm_num)) (ih a s).1
      · exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (ih a s).2
          (div_nonneg (Nat.cast_nonneg _) (by norm_num))
    let m := max (avg d k j false (w false)) (avg d k j true (w true))
    have h₀ : avg d k j false (v false) ≤ m := (aux false).2.trans (le_max_left _ _)
    have h₁ : avg d k j true (v true) ≤ m := (aux true).2.trans (le_max_right _ _)
    refine ⟨add_nonneg (mul_nonneg hp (aux false).1) (mul_nonneg hq (aux true).1), ?_⟩
    rw [value]
    change _ ≤ m
    have hm := (aux false).1.trans h₀
    nlinarith [mul_le_mul_of_nonneg_left h₀ hp, mul_le_mul_of_nonneg_left h₁ hq,
      mul_le_mul_of_nonneg_right hs hm]

theorem attainable (n k j e) : Hist d n k j e (value d n k j e) := by
  induction n generalizing k j e with
  | zero => rw [value]; exact Hist.terminal _ _ _
  | succ n ih =>
    let v := fun a s => value d n (k+1) (d.next k j a) (e+cost a s)
    have hv : ∀ a s, Hist d n (k+1) (d.next k j a) (e+cost a s) (v a s) :=
      fun _ _ => ih _ _ _
    rw [value]
    rcases le_total (avg d k j false (v false)) (avg d k j true (v true)) with h|h
    · rw [max_eq_right h]
      simpa only [zero_mul,zero_add,one_mul] using
        (Hist.step n k j e 0 1 v le_rfl (by norm_num) (by norm_num) hv)
    · rw [max_eq_left h]
      simpa only [zero_mul,add_zero,one_mul] using
        (Hist.step n k j e 1 0 v (by norm_num) le_rfl (by norm_num) hv)
#print axioms deadline
#print axioms reach_bound
#print axioms domination
#print axioms attainable
end Search503
