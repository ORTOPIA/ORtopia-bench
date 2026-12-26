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
