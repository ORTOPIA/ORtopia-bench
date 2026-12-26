import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.FieldSimp
open scoped BigOperators
noncomputable section
namespace Search500
-- counts, fraction, ranks, beta, success, momentDomain, pickup.
def frac (n : ℝ) (i : ℕ) := ((i:ℝ)-1)/n
def weight (u : ℕ) (n : ℝ) (k : ℕ) :=
  ((∑ i in Finset.Icc k u, (1-frac n i)*(frac n i)^(k-1)) + (frac n k)^k)/(u:ℝ)
def beta (x a c : ℝ) := ∫ y : ℝ in (0:ℝ)..x, y^(a-1) * (1-y)^(c-1)
def success (s : ℝ) (u : ℕ) (n : ℝ) :=
  ∑ k in Finset.Icc 1 u, weight u n k *
    (beta s k (n-k+1)/beta 1 k (n-k+1))
def domain (s : ℝ) (u : ℕ) (n : ℝ) :=
  ∀ k ∈ Finset.Icc 1 u, 0 < beta s k (n-k+1)
def pickup (s ρ : ℝ) (D u : ℕ) (n : ℝ) :=
  ρ * ∑ k in Finset.Icc 1 u, weight u n k *
    (beta s (k+1/(D:ℝ)) (n-k+1)/beta s k (n-k+1))

lemma beta11 (s : ℝ) : beta s 1 1 = s := by
  simp [beta, intervalIntegral.integral_const]
lemma beta21 (s : ℝ) : beta s 2 1 = s^2/2 := by
  have h : (2:ℝ) - 1 = 1 := by norm_num
  simp [beta,h,integral_id]
  <;> ring

theorem one (r : ℝ) :
    success r 1 1 = r ∧ (domain r 1 1 ↔ 0 < r) ∧
    (0 < r → pickup r 1 1 1 1 = r/2) := by
  have h : weight 1 1 1 = 1 := by simp [weight,frac]
  have e : (1:ℝ)+1 = 2 := by norm_num
  refine ⟨by simp [success,h,beta11], by simp [domain,beta11], ?_⟩
  intro hr
  simp only [pickup, Finset.Icc_self, Finset.sum_singleton,h, Nat.cast_one,
    div_one,sub_self,zero_add,one_mul,e,beta11,beta21]
  have hn : r ≠ 0 := ne_of_gt hr
  field_simp
  <;> ring

-- T=1, V=2, D=1, rho=1. Constant stocks m=n=1/2, arrival intensities 1/2.
def removal (r t : ℝ) := (1/2) * success r 1 1 / t
def running (r t : ℝ) :=
  (1/2)*t/2 + removal r t * pickup r 1 1 1 1 + (1/2)*(1-success r 1 1)
theorem steady (r t : ℝ) (batch : 1 ≤ 2*(1/2)*t) (horizon : t ≤ 1)
    (dynamics : 0 = 1/2 - removal r t) :
    t = 1 ∧ r = 1 ∧ domain r 1 1 ∧
      2*((1:ℝ)/2 + 1/2) + (∫ _x : ℝ in (0:ℝ)..1, running r t) = 5/2 := by
  have ht : t = 1 := by linarith
  subst t
  unfold removal at dynamics
  rw [(one r).1] at dynamics
  have hr : r = 1 := by linarith
  subst r
  exact ⟨rfl,rfl,(one 1).2.1.mpr (by norm_num),
    by norm_num [running,removal,(one 1).1,(one 1).2.2 (by norm_num),intervalIntegral.integral_const]⟩
#print axioms beta11
#print axioms beta21
#print axioms one
#print axioms steady
end Search500
