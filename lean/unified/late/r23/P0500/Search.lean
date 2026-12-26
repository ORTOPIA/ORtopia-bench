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

namespace Search500.Full
open MeasureTheory Set
variable {Z : Type} [Fintype Z] [Nonempty Z]

def paperWeight (u : ℕ) (n : ℝ) (k : ℕ) :=
  ((frac n k)^(k-1) +
    ∑ i in Finset.Ioc k u, (1-frac n i)*(frac n i)^(k-1))/(u:ℝ)

theorem rankBridge (u k : ℕ) (n : ℝ) (hk : k ∈ Finset.Icc 1 u) :
    weight u n k = paperWeight u n k := by
  obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hk
  have hs : Finset.Icc k u = insert k (Finset.Ioc k u) := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_Icc,Finset.mem_Ioc]
    omega
  have hp : frac n k ^ k = frac n k ^ (k-1) * frac n k := by
    conv_lhs => rhs; rw [show k = (k-1)+1 from by omega]
    rw [pow_succ]
  rw [weight,paperWeight,hs,Finset.sum_insert (by simp),hp]
  ring

abbrev Rank := ℕ → ℝ → ℕ → ℝ
def probability (P : Rank) (s : ℝ) (u : ℕ) (n : ℝ) :=
  ∑ k in Finset.Icc 1 u, P u n k * (beta s k (n-k+1)/beta 1 k (n-k+1))
def distance (P : Rank) (s ρ : ℝ) (D u : ℕ) (n : ℝ) :=
  ρ * ∑ k in Finset.Icc 1 u, P u n k *
    (beta s (k+1/(D:ℝ)) (n-k+1)/beta s k (n-k+1))
theorem probs : probability weight = probability paperWeight := by
  funext s u n
  exact Finset.sum_congr rfl fun k hk => by rw [rankBridge _ _ _ hk]
theorem distances : distance weight = distance paperWeight := by
  funext s ρ D u n
  unfold distance
  congr 1
  exact Finset.sum_congr rfl fun k hk => by rw [rankBridge _ _ _ hk]

structure City (Z : Type) where
  T : ℝ
  D : ℕ
  p : ℝ
  V : Z → ℝ
  dem : Z → ℝ → ℝ
  supRate : Z → ℝ → ℝ
  m0 : Z → ℝ
  n0 : Z → ℝ
  valid : 0 < T ∧ 0 < D ∧ 1 ≤ p ∧ ∀ z, 0 < V z
  rates : ∀ z t, t ∈ Icc 0 T → 0 ≤ dem z t ∧ 0 ≤ supRate z t
def ball (a : ℝ) := ∫ x in Ioi (0:ℝ), x^a / Real.exp x
def radius (d : City Z) (z : Z) :=
  (ball ((d.D:ℝ)/d.p))^(1/(d.D:ℝ))/(2 * ball (1/d.p)) * (d.V z)^(1/(d.D:ℝ))
structure Control (Z : Type) where
  τ : ℝ → ℝ
  r : Z → ℝ → ℝ
  m : Z → ℝ → ℝ
  n : Z → ℝ → ℝ
  u : Z → ℝ → ℕ
def initial (d : City Z) (x : Control Z) := ∀ z, x.m z 0 = d.m0 z ∧ x.n z 0 = d.n0 z
def cutoff (d : City Z) (x : Control Z) (z : Z) (t : ℝ) :=
  (x.r z t * radius d z / radius d z)^d.D
def count (d : City Z) (x : Control Z) (z : Z) (t : ℝ) :=
  (x.u z t : ℝ) = d.V z * x.m z t ∧ 0 < x.u z t ∧
    (x.u z t : ℝ) ≤ d.V z * x.n z t
def batch (d : City Z) (x : Control Z) := ∀ z t, t ∈ Icc 0 d.T →
  0 < x.τ t ∧ x.τ t ≤ d.T ∧ 1 ≤ d.V z * d.dem z t * x.τ t ∧ x.r z t ∈ Icc 0 1

theorem batchBridge (a t : ℝ) (ha : 0 ≤ a) (ht : 0 < t) :
    1 ≤ a*t ↔ 0 < a ∧ 1/a ≤ t := by
  constructor
  · intro h
    have hp : 0 < a := lt_of_le_of_ne ha (by intro hz; rw [← hz,zero_mul] at h; norm_num at h)
    exact ⟨hp,(div_le_iff hp).mpr (by rwa [mul_comm])⟩
  · rintro ⟨h,h'⟩
    rw [mul_comm]
    exact (div_le_iff h).mp h'

def removalRate (P : Rank) (d : City Z) (x : Control Z) (z : Z) (t : ℝ) :=
  x.m z t * probability P (cutoff d x z t) (x.u z t) (d.V z*x.n z t) / x.τ t
def dynamics (P : Rank) (d : City Z) (x : Control Z) :=
  ∀ z t, t ∈ Icc 0 d.T →
    HasDerivWithinAt (x.m z) (d.dem z t - removalRate P d x z t) (Icc 0 d.T) t ∧
    HasDerivWithinAt (x.n z) (d.supRate z t - removalRate P d x z t) (Icc 0 d.T) t
def surplus (d : City Z) (x : Control Z) := ∀ z t, t ∈ Icc 0 d.T →
  x.n z t - x.m z t = d.n0 z - d.m0 z + (∫ v in (0:ℝ)..t, d.supRate z v - d.dem z v) ∧
  0 ≤ x.n z t - x.m z t
def policy (d : City Z) (x : Control Z) :=
  Measurable (fun t : Icc 0 d.T => x.τ t) ∧ ∀ z, Measurable (fun t : Icc 0 d.T => x.r z t)
def feasible (P : Rank) (d : City Z) (x : Control Z) :=
  initial d x ∧ policy d x ∧ batch d x ∧ dynamics P d x ∧ surplus d x ∧
  ∀ z t, t ∈ Icc 0 d.T → 0 ≤ x.m z t ∧ x.m z t ≤ x.n z t ∧ count d x z t ∧
    domain (cutoff d x z t) (x.u z t) (d.V z*x.n z t)
def runningCost (P : Rank) (d : City Z) (x : Control Z) (t : ℝ) :=
  ∑ z, (d.dem z t*x.τ t/2 + removalRate P d x z t *
    distance P (cutoff d x z t) (radius d z) d.D (x.u z t) (d.V z*x.n z t) +
    x.m z t * (1 - probability P (cutoff d x z t) (x.u z t) (d.V z*x.n z t)))
def terminal (d : City Z) (x : Control Z) :=
  ∑ z, d.V z * (x.m z d.T + x.n z d.T)
def total (P : Rank) (d : City Z) (x : Control Z) :=
  terminal d x + ∫ t in (0:ℝ)..d.T, runningCost P d x t
theorem trajectoryBridge (d : City Z) (x : Control Z) :
    (feasible weight d x ↔ feasible paperWeight d x) ∧
    total weight d x = total paperWeight d x := by
  simp only [feasible,dynamics,total,runningCost,removalRate,probs,distances,iff_self,and_self]

#print axioms rankBridge
#print axioms batchBridge
#print axioms trajectoryBridge
end Search500.Full

