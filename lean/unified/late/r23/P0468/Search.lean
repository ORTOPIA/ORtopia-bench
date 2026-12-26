import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.Analysis.SpecialFunctions.Exp
open MeasureTheory
noncomputable section
namespace Search468
-- Two classes, two servers. lambda=(1,1), mu=(2,2), slack 1/4.
-- Bernoulli means 3/4,1/4,1/5,3/5 in row order.
def flow (a b c d : ℝ) := 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧
  a+b = 1 ∧ c+d = 1 ∧ a+c ≤ 7/4 ∧ b+d ≤ 7/4
def earn (a b c d : ℝ) := 3/4*a + 1/4*b + 1/5*c + 3/5*d

-- balance, comparison, optFlow: the static optimum.
theorem static : flow 1 0 0 1 ∧ earn 1 0 0 1 = 27/20 ∧
    ∀ a b c d, flow a b c d → earn a b c d ≤ 27/20 ∧
      (earn a b c d = 27/20 → a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1) := by
  refine ⟨by norm_num [flow], by norm_num [earn],?_⟩
  rintro a b c d ⟨ha,hb,hc,hd,h1,h2,_,_⟩
  unfold earn
  exact ⟨by linarith,fun h => ⟨by linarith,by linarith,by linarith,by linarith⟩⟩

-- physical, once and departures: when both first service requirements exceed t,
-- neither server can have finished its first job, whatever the route or its start time.
def early (s₁ s₂ : ℝ) := if 1/16 < s₁ ∧ 1/16 < s₂ then (0:ℝ) else 1
theorem pointwise (n a b c d s₁ s₂ : ℝ)
    (nonneg : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d) (once : a+b+c+d ≤ n)
    (left : 1/16 < s₁ → a+c = 0) (right : 1/16 < s₂ → b+d = 0) :
    earn a b c d ≤ (3/4)*(n*early s₁ s₂) := by
  obtain ⟨ha,hb,hc,hd⟩ := nonneg
  unfold early earn
  split
  · rename_i h
    linarith [left h.1,right h.2]
  · linarith

-- primitives and induced: n counts both arrival streams at t=1/16. The expected
-- product below uses independence of the first two service clocks from both arrivals.
theorem transient {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (n s₁ s₂ a b c d : Ω → ℝ)
    (h : ∀ w, 0 ≤ a w ∧ 0 ≤ b w ∧ 0 ≤ c w ∧ 0 ≤ d w)
    (once : ∀ w, a w+b w+c w+d w ≤ n w)
    (l : ∀ w, 1/16 < s₁ w → a w+c w = 0) (r : ∀ w, 1/16 < s₂ w → b w+d w = 0)
    (arrival : (∫ w, n w ∂P) = 2*(1/16))
    (survive : (∫ w, early (s₁ w) (s₂ w) ∂P) = 1-Real.exp (-4*(1/16)))
    (indep : (∫ w, n w * early (s₁ w) (s₂ w) ∂P) =
      (∫ w, n w ∂P) * (∫ w, early (s₁ w) (s₂ w) ∂P))
    (hi : Integrable (fun w => n w * early (s₁ w) (s₂ w)) P)
    (hg : Integrable (fun w => earn (a w) (b w) (c w) (d w)) P) :
    (∫ w, earn (a w) (b w) (c w) (d w) ∂P)/(1/16) ≤ 3/8 ∧ (3:ℝ)/8 < 27/20 := by
  have bound : ∀ w, earn (a w) (b w) (c w) (d w) ≤
      (3/4:ℝ) • (n w * early (s₁ w) (s₂ w)) :=
    fun w => pointwise _ _ _ _ _ _ _ (h w) (once w) (l w) (r w)
  have hv := integral_mono hg (hi.smul (3/4:ℝ)) bound
  change (∫ w, earn (a w) (b w) (c w) (d w) ∂P) ≤
      ∫ w, (3/4:ℝ) • (n w * early (s₁ w) (s₂ w)) ∂P at hv
  rw [integral_smul,smul_eq_mul,indep,arrival,survive] at hv
  exact ⟨by linarith [Real.add_one_le_exp (-4*(1/16))], by norm_num⟩

#print axioms static
#print axioms pointwise
#print axioms transient
end Search468

-- Start of r23 mathematical audit
namespace R23Routing
noncomputable section
open Filter
open scoped Topology BigOperators
variable {I J : Type} [Fintype I] [Fintype J]
abbrev Flows (I J : Type) := I → J → ℝ
def admissible (a : I → ℝ) (b : J → ℝ) (x : Flows I J) :=
  (∀ i j, 0 ≤ x i j) ∧ (∀ i, ∑ j, x i j = a i) ∧ ∀ j, ∑ i, x i j ≤ b j
def benchmark (θ x : Flows I J) := ∑ i, ∑ j, θ i j*x i j
def regret (θ x : Flows I J) (m : ℝ → Flows I J) (s : ℝ) :=
  ∑ i, ∑ j, θ i j * (s*x i j-m s i j)
def dual (θ : Flows I J) (v : I → ℝ) (w : J → ℝ) :=
  (∀ j, 0 ≤ w j) ∧ (∀ i j, θ i j ≤ v i + w j)
def stable (a : I → ℝ) (m : ℝ → Flows I J) :=
  ∀ i, ∃ z : ℝ, 0 ≤ z ∧ Tendsto (fun t => t*a i - ∑ j, m t i j) atTop (𝓝 z)
def workload (b : J → ℝ) (m : ℝ → Flows I J) :=
  ∀ t : ℝ, 0 ≤ t → ∀ j, (∑ i, m t i j) ≤ t*b j
def rate (θ : Flows I J) (m : ℝ → Flows I J) (s : ℝ) := benchmark θ (m s)/s

theorem unpack (θ x : Flows I J) (m : ℝ → Flows I J) (s : ℝ) :
    regret θ x m s = s * benchmark θ x - benchmark θ (m s) := by
  simp only [regret,benchmark,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem dualBound (a : I → ℝ) (b : J → ℝ) (θ x : Flows I J)
    (v : I → ℝ) (w : J → ℝ) (hf : admissible a b x) (hd : dual θ v w) :
    benchmark θ x ≤ (∑ i, v i*a i) + ∑ j, w j*b j := by
  calc
    _ ≤ ∑ i, ∑ j, (v i+w j)*x i j :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (hd.2 i j) (hf.1 i j)
    _ = (∑ i, v i*a i) + ∑ j, ∑ i, w j*x i j := by
      simp only [add_mul,Finset.sum_add_distrib]
      congr 1
      · simp only [← Finset.mul_sum,hf.2.1]
      · exact Finset.sum_comm
    _ ≤ _ := by
      apply add_le_add_left
      apply Finset.sum_le_sum
      intro j _
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hf.2.2 j) (hd.1 j)

theorem limitFlow (a : I → ℝ) (b : J → ℝ) (m : ℝ → Flows I J)
    (θ x : Flows I J) (hn : ∀ t i j, 0 ≤ t → 0 ≤ m t i j)
    (st : stable a m) (cap : workload b m)
    (hl : ∀ i j, Tendsto (fun t => m t i j/t) atTop (𝓝 (x i j))) :
    admissible a b x ∧ Tendsto (rate θ m) atTop (𝓝 (benchmark θ x)) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i j
    apply ge_of_tendsto (hl i j)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact div_nonneg (hn _ _ _ ht.le) ht.le
  · intro i
    obtain ⟨z,_,hz⟩ := st i
    have h : Tendsto (fun t => a i - ∑ j, m t i j/t) atTop (𝓝 (a i-∑ j, x i j)) :=
      tendsto_const_nhds.sub (tendsto_finset_sum _ (fun j _ => hl i j))
    have h' : Tendsto (fun t : ℝ => a i - ∑ j, m t i j/t) atTop (𝓝 0) := by
      apply (hz.div_atTop tendsto_id).congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      dsimp only [id_eq]
      rw [sub_div,mul_comm t, mul_div_cancel_right₀ _ ht.ne',Finset.sum_div]
    exact (sub_eq_zero.mp (tendsto_nhds_unique h h')).symm
  · intro j
    have h : Tendsto (fun t => ∑ i, m t i j/t) atTop (𝓝 (∑ i, x i j)) :=
      tendsto_finset_sum _ (fun i _ => hl i j)
    apply le_of_tendsto h
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [← Finset.sum_div,div_le_iff ht,mul_comm]
    exact cap t ht.le j
  · have h : Tendsto (fun t => ∑ i, ∑ j, θ i j*(m t i j/t)) atTop
        (𝓝 (benchmark θ x)) := tendsto_finset_sum _ (fun i _ =>
        tendsto_finset_sum _ (fun j _ => tendsto_const_nhds.mul (hl i j)))
    apply h.congr
    intro t
    simp only [rate,benchmark,Finset.sum_div,mul_div_assoc]
#print axioms unpack
#print axioms dualBound
#print axioms limitFlow
end
end R23Routing
