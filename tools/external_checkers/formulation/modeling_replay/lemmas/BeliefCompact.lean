import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic

open Filter Set Metric
open scoped BigOperators Topology
namespace ClaudeBelief538
noncomputable section
variable {K S T : Type*} [Fintype K]
abbrev Belief (K : Type*) [Fintype K] := stdSimplex ℝ K
def mix (b : Belief K) (g : K → ℝ) : ℝ := ∑ k, b.val k * g k
def variation (b c : Belief K) : ℝ := ∑ k, |b.val k-c.val k|
theorem mixBound (b c : Belief K) (g : K → ℝ) (hg : ∀ k, 0 ≤ g k ∧ g k ≤ 1) :
    |mix b g - mix c g| ≤ variation b c := by
  unfold mix variation
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [← sub_mul,abs_mul,abs_of_nonneg (hg i).1]
  exact (mul_le_mul_of_nonneg_left (hg i).2 (abs_nonneg _)).trans_eq (mul_one _)

theorem leMetric (b c : Belief K) : variation b c ≤ (Fintype.card K : ℝ) * dist b c := by
  unfold variation
  calc
    _ ≤ ∑ _i : K, dist b c := Finset.sum_le_sum fun i _ => by
      simpa [Real.dist_eq] using (dist_le_pi_dist b.val c.val i)
    _ = _ := by simp

-- n-stage average payoff conditional on each initial state for fixed public
-- policies. The policies have the same domain of public histories at all beliefs.
abbrev Table (K S T : Type*) := ℕ → S → T → K → ℝ
def pay (g : Table K S T) (b : Belief K) (n : ℕ) (s : S) (t : T) := mix b (g n s t)
def bounded (g : Table K S T) := ∀ n s t k, 0 ≤ g n s t k ∧ g n s t k ≤ 1
def saddle (g : Table K S T) (V : ℕ → Belief K → ℝ) : Prop :=
  ∀ n b, (∃ s, ∀ t, V n b ≤ pay g b n s t) ∧ (∃ t, ∀ s, pay g b n s t ≤ V n b)

theorem valueLipschitz (g : Table K S T) (V : ℕ → Belief K → ℝ)
    (hb : bounded g) (h : saddle g V) (n : ℕ) (b c : Belief K) :
    |V n b - V n c| ≤ variation b c := by
  have one (x y : Belief K) : V n x - V n y ≤ variation x y := by
    obtain ⟨s,hs⟩ := (h n x).1
    obtain ⟨t,ht⟩ := (h n y).2
    have q := (le_abs_self _).trans (mixBound x y _ (hb n s t))
    exact (sub_le_sub (hs t) (ht s)).trans q
  have hsym : variation c b = variation b c := by
    simp only [variation,abs_sub_comm (c.val _) (b.val _)]
  exact abs_le.mpr ⟨by have h' := one c b; rw [hsym] at h'; linarith,one b c⟩

theorem finiteNet (e : ℝ) (he : 0 < e) :
    ∃ F : Set (Belief K), F.Finite ∧ ∀ b, ∃ c ∈ F, variation b c < e := by
  let C : ℝ := (Fintype.card K : ℝ)+1
  have hC : 0<C := by dsimp [C]; positivity
  obtain ⟨F,_,hF,cover⟩ := (isCompact_univ (X:=Belief K)).finite_cover_balls (div_pos he hC)
  refine ⟨F,hF,fun b => ?_⟩
  obtain ⟨c,hc,hd⟩ : ∃ c∈F, b∈ball c (e/C) := by
    rcases mem_iUnion.mp (cover (mem_univ b)) with ⟨c,h⟩
    rcases mem_iUnion.mp h with ⟨hc,hd⟩
    exact ⟨c,hc,hd⟩
  refine ⟨c,hc,(leMetric b c).trans_lt ?_⟩
  have hh := (lt_div_iff hC).mp (mem_ball.mp hd)
  dsimp [C] at hh
  nlinarith [dist_nonneg (x:=b) (y:=c)]

theorem uniformValues (g : Table K S T) (V : ℕ → Belief K → ℝ) (z : ℝ)
    (hb : bounded g) (h : saddle g V)
    (pointwise : ∀ b, Tendsto (fun n => V n b) atTop (𝓝 z)) :
    ∀ e > 0, ∃ M, ∀ n ≥ M, ∀ b, |V n b-z|<e := by
  intro e he
  obtain ⟨F,hF,hcover⟩ := finiteNet (K:=K) (e/2) (half_pos he)
  have atCenters : ∀ᶠ n : ℕ in atTop, ∀ c∈F, |V n c-z|<e/2 := by
    apply hF.eventually_all.mpr
    intro c _
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp (pointwise c) (e/2) (half_pos he))
  obtain ⟨M,hM⟩ := eventually_atTop.mp atCenters
  refine ⟨M,fun n hn b => ?_⟩
  obtain ⟨c,hc,hclose⟩ := hcover b
  have hbc := (valueLipschitz g V hb h n b c).trans_lt hclose
  have := hM n hn c hc
  have htri := abs_sub_le (V n b) (V n c) z
  linarith

-- A cutoff valid at all beliefs for near-optimal public policies. A center's
-- fixed continuation policies are admissible away from the center and their
-- values change by at most the initial belief's L1 perturbation.
theorem uniformStrategies (g : Table K S T) (hb : bounded g) (z : ℝ)
    (security : ∀ b : Belief K, ∀ e > 0, ∃ s t N, ∀ n ≥ N,
      (∀ u, z-e ≤ pay g b n s u) ∧ (∀ v, pay g b n v t ≤ z+e)) :
    ∀ e > 0, ∃ M : ℕ, ∀ b : Belief K, ∃ s t, ∀ n ≥ M,
      (∀ u, z-e ≤ pay g b n s u) ∧ (∀ v, pay g b n v t ≤ z+e) := by
  intro e he
  obtain ⟨F,hF,hcover⟩ := finiteNet (K:=K) (e/2) (half_pos he)
  choose s t N hN using fun b => security b (e/2) (half_pos he)
  have eventually : ∀ᶠ n : ℕ in atTop, ∀ c∈F, N c ≤ n := by
    exact hF.eventually_all.mpr (fun c _ => eventually_ge_atTop _)
  obtain ⟨M,hM⟩ := eventually_atTop.mp eventually
  refine ⟨M,fun b => ?_⟩
  obtain ⟨c,hc,hclose⟩ := hcover b
  refine ⟨s c,t c,fun n hn => ?_⟩
  obtain ⟨low,high⟩ := hN c n (hM n hn c hc)
  constructor
  · intro u
    have near := abs_le.mp (mixBound b c _ (hb n (s c) u))
    have h := low u
    unfold pay at *
    linarith
  · intro v
    have near := abs_le.mp (mixBound b c _ (hb n v (t c)))
    have h := high v
    unfold pay at *
    linarith

-- Finite histories under fixed policies can be conditioned on their initial
-- state before applying the initial distribution. F contains full state and
-- public action histories; w k f is the product of the transition and action
-- probabilities after fixing k. The two identities use finite sums, including
-- paths or initial states of mass zero.
theorem conditionalCoefficient {F : Type*} [Fintype F]
    (w : K → F → ℝ) (rw : K → F → ℝ) (hw : ∀ k f, 0 ≤ w k f)
    (hm : ∀ k, ∑ f, w k f = 1) (hr : ∀ k f, 0 ≤ rw k f ∧ rw k f ≤ 1) (k : K) :
    0 ≤ ∑ f, w k f * rw k f ∧ (∑ f, w k f * rw k f) ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw k i) (hr k i).1)
  · rw [← hm k]
    exact Finset.sum_le_sum (fun i _ =>
      (mul_le_mul_of_nonneg_left (hr k i).2 (hw k i)).trans_eq (mul_one _))

theorem initialMixture {F : Type*} [Fintype F]
    (w rw : K → F → ℝ) (b : Belief K) :
    (∑ f, ∑ k, (b.val k * w k f) * rw k f) =
        mix b (fun k => ∑ f, w k f * rw k f) := by
  unfold mix
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum,mul_assoc]

#print axioms initialMixture
#print axioms conditionalCoefficient
#print axioms mixBound
#print axioms valueLipschitz
#print axioms finiteNet
#print axioms uniformValues
#print axioms uniformStrategies
end
end ClaudeBelief538
