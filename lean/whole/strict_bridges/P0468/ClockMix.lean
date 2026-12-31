import QueueLaw
import Mathlib.Tactic.FieldSimp
open DispatchQueue468 ProbabilityTheory Filter Finset
open scoped BigOperators Topology NNReal
noncomputable section
namespace Exact468
set_option maxHeartbeats 1500000

def tick (t : ℝ) : ℕ → ℝ := poissonPMFReal (Real.toNNReal (3*t))
lemma pmf (t : ℝ) : HasSum (tick t) 1 := poissonPMFRealSum _
lemma tickPos (t : ℝ) (n : ℕ) : 0 ≤ tick t n := poissonPMFReal_nonneg
lemma tickEq {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    tick t n = Real.exp (-(3*t)) * (3*t)^n / n.factorial := by
  simp only [tick,poissonPMFReal,Real.coe_toNNReal _ (by linarith : 0 ≤ 3*t)]

lemma tickMean (t : ℝ) (ht : 0 ≤ t) :
    HasSum (fun n : ℕ => tick t n * ((n:ℝ)/3)) t := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [range_one,sum_singleton,Nat.cast_zero,zero_div,mul_zero,sub_zero]
  have h := (pmf t).mul_left t
  rw [mul_one] at h
  convert h using 1
  funext n
  rw [tickEq ht, tickEq ht, Nat.factorial_succ,pow_succ]
  push_cast
  have _h1 : (n:ℝ)+1 ≠ 0 := by positivity
  have h2 : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  field_simp
  ring

lemma tickSmall (n : ℕ) : Tendsto (fun t => tick t n) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
    (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<3))).div_const (n.factorial:ℝ)
  rw [zero_div] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [tickEq ht,mul_comm (Real.exp _)]
  rfl

lemma laterMass (k : ℕ) : Tendsto (fun t => ∑' n : ℕ, tick t (n+k)) atTop (𝓝 1) := by
  have h : Tendsto (fun t => ∑ n ∈ range k, tick t n) atTop (𝓝 0) := by
    simpa using (tendsto_finset_sum (range k) (fun n _ => tickSmall n))
  have e := (tendsto_const_nhds (x := (1:ℝ))).sub h
  rw [sub_zero] at e
  apply e.congr'
  refine eventually_of_forall (fun t => ?_)
  have hsum := sum_add_tsum_nat_add k (pmf t).summable
  rw [(pmf t).tsum_eq] at hsum
  dsimp only
  linarith

def population (t : ℝ) : ℝ := ∑' n, tick t n * mean n
lemma popSum (t : ℝ) : Summable (fun n => tick t n * mean n) :=
  Summable.of_nonneg_of_le (fun n => mul_nonneg (tickPos t n) (meanBounds n).1)
    (fun n => mul_le_of_le_one_right (tickPos t n) (meanBounds n).2) (pmf t).summable

lemma popPos (t : ℝ) : 0 ≤ population t :=
  tsum_nonneg (fun n => mul_nonneg (tickPos t n) (meanBounds n).1)

lemma popCap (t : ℝ) : population t ≤ 1 := by
  calc
    _ ≤ ∑' n, tick t n := tsum_le_tsum
        (fun n => mul_le_of_le_one_right (tickPos _ _) (meanBounds _).2)
        (popSum t) (pmf t).summable
    _ = 1 := (pmf t).tsum_eq

lemma popLimitFrom (lim : Tendsto mean atTop (𝓝 1)) :
    Tendsto population atTop (𝓝 1) := by
  apply tendsto_order.mpr
  refine ⟨?_,fun b hb => eventually_of_forall (fun t => lt_of_le_of_lt (popCap t) hb)⟩
  intro b hb
  obtain ⟨k,hk⟩ := (lim.eventually (Ioi_mem_nhds hb)).exists
  change b < mean k at hk
  have h := (laterMass k).const_mul (mean k)
  rw [mul_one] at h
  filter_upwards [h.eventually (Ioi_mem_nhds hk)] with t ht
  apply lt_of_lt_of_le ht
  change mean k * (∑' n : ℕ, tick t (n+k)) ≤ population t
  rw [← tsum_mul_left]
  refine tsum_le_tsum_of_inj (fun n : ℕ => n+k) (fun i j h => Nat.add_right_cancel h)
    (fun n _ => mul_nonneg (tickPos _ _) (meanBounds _).1) ?_
    (((summable_nat_add_iff k).mpr (pmf t).summable).mul_left _) (popSum t)
  intro n
  rw [mul_comm (mean k)]
  exact mul_le_mul_of_nonneg_left (meanMono (Nat.le_add_left _ _)) (tickPos _ _)
end Exact468
#print axioms Exact468.tickMean
#print axioms Exact468.popLimitFrom
