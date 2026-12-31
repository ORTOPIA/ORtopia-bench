import PlanGraph
import Submission
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace MemoryProfit
open WholeReference PlanGraph
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

-- Prefix and infinite-horizon objectives agree at every feasible policy.
theorem prefixSup {f g : ℕ → ℝ} (lo : ∀ i, 0 ≤ f i) (hs : Summable f)
    (prefixValue : ∀ n, g n = ∑ t in Finset.range n, f t) :
    sSup (Set.range g) = ∑' i, f i := by
  have upper : ∀ n, g n ≤ ∑' i, f i := by
    intro n
    rw [prefixValue]
    exact sum_le_tsum _ (fun i _ => lo i) hs
  apply le_antisymm
  · exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨n,rfl⟩; exact upper n)
  · apply le_of_tendsto hs.hasSum.tendsto_sum_nat
    apply Filter.eventually_of_forall
    intro n
    rw [← prefixValue]
    exact le_csSup ⟨_,by rintro _ ⟨m,rfl⟩; exact upper m⟩ (Set.mem_range_self _)

-- Finite convolution, including zero memory and the empty prefix.
def closed (a z : ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  a^n*z + (1-a)*(∑ k in Finset.range n, a^(n-1-k)*x k)

theorem nextClosed (a z : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    closed a z x (n+1) = a * closed a z x n + (1-a)*x n := by
  have shift : (∑ k in Finset.range n, a^(n-k)*x k) =
      a*(∑ k in Finset.range n, a^(n-1-k)*x k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k hk
    have h := Finset.mem_range.mp hk
    rw [show n-k = n-1-k+1 by omega, pow_succ]
    ring
  unfold closed
  rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, shift, pow_succ]
  ring

theorem memory (d : Data) (x : ℕ → ℝ) (n : ℕ) :
    referencePrice d x n = closed d.memory d.initial x n := by
  induction n with
  | zero => simp [referencePrice,closed]
  | succ n ih => rw [referencePrice,ih,nextClosed]

theorem profit (p : GParam) (d : Data) (x : ℕ → ℝ) (hd : valid d)
    (hx : ∀ t, 0 ≤ x t ∧ x t ≤ d.ceilingPrice) :
    (model p).value d x = (submitted p).value d x := by
  obtain ⟨hi,hc,m,m1,q,q1,_,b,g,l,_,top,_⟩ := hd
  have cap := hi.trans hc
  have revenue := (le_div_iff (add_pos_of_pos_of_nonneg b l)).mp top
  let r := referencePrice d x
  have range : ∀ t, 0 ≤ r t ∧ r t ≤ d.ceilingPrice := by
    intro t
    induction t with
    | zero => exact ⟨hi,hc⟩
    | succ n ih =>
      simp only [r, referencePrice]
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
  have prefixValue : ∀ n, partialProfit d x n = ∑ t in Finset.range n, f t := by
    intro n
    simp only [partialProfit,f,r]
    exact Fin.sum_univ_eq_sum_range (fun t => d.discount^t * x t *
      demand d (referencePrice d x t) (x t)) n
  change sSup (Set.range (partialProfit d x)) = _
  rw [prefixSup lower series prefixValue]
  unfold submitted
  dsimp only
  apply tsum_congr
  intro n
  change d.discount^n * x n * demand d (referencePrice d x n) (x n) = _
  rw [memory]
  let a := closed d.memory d.initial x n
  change d.discount^n * x n * demand d a (x n) =
    d.discount^n * (x n * (d.intercept - d.slope*x n + d.gain*max (a-x n) 0 -
      d.loss*max (x n-a) 0))
  unfold demand
  have opposite : min (a-x n) 0 = -max (x n-a) 0 := by
    rcases le_total a (x n) with h | h
    · rw [min_eq_left (by linarith),max_eq_left (by linarith)]
      ring
    · rw [min_eq_right (by linarith),max_eq_right (by linarith),neg_zero]
  rw [opposite]
  ring

theorem allPrices (p : GParam) :
    Equivalent (WholeReference.model p) (submitted p) := by
  refine equivalentOfTransfers ?_ ?_ ?_
  · rfl
  · intro d hd x hx
    exact ⟨x, hx, rfl, (profit p d x hd hx).symm⟩
  · intro d hd x hx
    exact ⟨x, hx, rfl, profit p d x hd hx⟩
end
end MemoryProfit
#print axioms MemoryProfit.prefixSup
#print axioms MemoryProfit.nextClosed
#print axioms MemoryProfit.memory
#print axioms MemoryProfit.profit
#print axioms MemoryProfit.allPrices
