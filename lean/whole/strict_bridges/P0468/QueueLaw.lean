import Parameterized
import Mathlib.Probability.Distributions.Poisson
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/- Uniformized M/M/1 with mean arrival rate 1, service rate 2,
   no customer at time zero. The transition at a potential service
   event leaves an empty system unchanged. -/
namespace DispatchQueue468
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology BigOperators NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

def tail : ℕ → ℕ → ℝ
 | 0,k => if k=0 then 1 else 0
 | _+1,0 => 1
 | n+1,k+1 => (tail n k + 2 * tail n (k+2))/3

theorem bounds (n k : ℕ) : 0 ≤ tail n k ∧ tail n k ≤ (1/2 : ℝ)^k := by
  induction n generalizing k with
  | zero =>
    cases k
    · norm_num [tail]
    · simp [tail]
  | succ n ih =>
    cases k with
    | zero => norm_num [tail]
    | succ k =>
      rw [tail]
      obtain ⟨a,b⟩ := ih k
      obtain ⟨c,d⟩ := ih (k+2)
      rw [pow_add] at d
      rw [pow_succ]
      constructor <;> linarith

theorem increasing (n k : ℕ) : tail n k ≤ tail (n+1) k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [tail]
    | succ k =>
      rw [tail,if_neg (Nat.succ_ne_zero k)]
      exact (bounds _ _).1
  | succ n ih =>
    cases k with
    | zero => simp [tail]
    | succ k =>
      change (tail n k + 2*tail n (k+2))/3 ≤ (tail (n+1) k + 2*tail (n+1) (k+2))/3
      linarith [ih k,ih (k+2)]

/-- Conditional mean number in system given n ticks. -/
def mean (n : ℕ) := ∑ k ∈ range n, tail n (k+1)

theorem meanBounds (n : ℕ) : 0 ≤ mean n ∧ mean n ≤ 1 := by
  constructor
  · exact sum_nonneg (fun k _ => (bounds n (k+1)).1)
  · have geo : (∑ k ∈ range n, (1/2:ℝ)^(k+1)) = 1 - (1/2:ℝ)^n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ,ih,pow_succ]
        ring
    calc
      mean n ≤ ∑ k ∈ range n, (1/2:ℝ)^(k+1) :=
        sum_le_sum (fun k _ => (bounds n (k+1)).2)
      _ ≤ 1 := by rw [geo]; exact sub_le_self _ (by positivity)

theorem meanMono : Monotone mean := by
  apply monotone_nat_of_le_succ
  intro n
  unfold mean
  rw [sum_range_succ]
  exact le_trans (sum_le_sum (fun k _ => increasing n (k+1)))
    (le_add_of_nonneg_right (bounds (n+1) (n+1)).1)

end
end DispatchQueue468
#print axioms DispatchQueue468.meanBounds
