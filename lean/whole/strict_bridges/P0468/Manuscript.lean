import StaticSource

/-!
P0468, the static specialization of the original structured-math-1 model.

The manuscript permits one fixed vertex in every phase. Such policies
are nonanticipating. With full compatibility and positive slack, static
thinning, FCFS and no switching reduce each server to an initially empty
M/M/1. The collection of policy choices includes these static policies,
independently of whether they maximize the reward. We test a necessary
condition on a full implementation. No particular raw type, projection,
sampling space or public name for the submitted policy is required.
-/
open LearningQueues Filter
open scoped BigOperators Topology Classical
noncomputable section
namespace Manuscript
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8500

abbrev Models := ∀ p : GParam, ModelJudge.Model (GInput p) (GPlan p) (GValue p)

/-- A subdomain of the manuscript: square full compatibility, positive
    rates, strict Bernoulli means, Hall stability and C1_phased. The latter
    upper bound is written without division by the number of servers. -/
def Domain (p : GParam) (b : GInput p) : Prop :=
  2 ≤ p.order ∧
  (∀ i, 0 < b.arrival i) ∧ (∀ j, 0 < b.service j) ∧
  (∀ i j, 0 < b.trueMean i j ∧ b.trueMean i j < 1) ∧
  (∀ S : Finset (I p), S.Nonempty →
    (∑ i ∈ S, b.arrival i) < (∑ j, b.service j)) ∧
  0 < b.epsilon ∧ (∀ j, b.epsilon ≤ b.service j) ∧
  (∑ i, b.arrival i) + p.order * b.epsilon ≤ ∑ j, b.service j

/-- Static action: one vertex throughout infinitely many unit phases.
    We only invoke the transfer when the static expected constraints also
    have a witness. Requiring this certificate weakens the obligation on
    the submission. There is no claim that arbitrary curves satisfying
    C2 and C3 suffice to define a stochastic policy. -/
def Static (p : GParam) (b : GInput p) (a : Flow p) : Prop :=
  vertex b b.epsilon a ∧
  ∃ D : ℝ → Flow p,
    (∀ i j t, 0 ≤ t → 0 ≤ D t i j ∧ D t i j ≤ b.arrival i * t) ∧
    (∀ j t, 0 ≤ t → (∑ i, D t i j) ≤ t * (b.service j - b.epsilon)) ∧
    (∀ i, ∃ v : ℝ, 0 ≤ v ∧
      Tendsto (fun t => b.arrival i*t - ∑ j, D t i j) atTop (𝓝 v)) ∧
    (∀ i j, Tendsto (fun t => D t i j / t) atTop (𝓝 (a i j)))

/-- For a fixed action a, phase_probabilities and phase_thinning give
    mean line arrivals a[i,j]*T. By initial_phased, phase_no_switch and
    conservation they equal expected completions plus expected customers
    still in that same line (including the job in service). This is also
    the static_C2/static_type_marks specialization. Only these two
    nonnegative counts and the exact objective obj at a positive horizon
    are required. A horizon may even be chosen separately for each action.
    Neither the transfer nor its domain refers to the reference answer. -/
def Preserves (s : Models) : Prop :=
  ∀ p (b : GInput p), Domain p b → ∀ a : Flow p, Static p b a →
    ∃ (T : ℝ) (D N : Flow p) (z : (s p).Raw b),
      0 < T ∧
      (∀ i j, 0 ≤ D i j ∧ 0 ≤ N i j ∧ D i j + N i j = a i j * T) ∧
      (s p).feasible b z ∧
      (s p).value b z = (∑ i, ∑ j, b.trueMean i j * D i j) / T

lemma staticUpper {p : GParam} {b : GInput p} {a D N : Flow p} {T : ℝ}
    (h : Domain p b) (ht : 0 < T)
    (hcounts : ∀ i j, 0 ≤ D i j ∧ 0 ≤ N i j ∧ D i j + N i j = a i j * T) :
    (∑ i, ∑ j, b.trueMean i j * D i j) / T ≤ rewardRate b a := by
  apply (div_le_iff ht).mpr
  unfold rewardRate
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (hcounts i j).2.1).trans_eq (hcounts i j).2.2)
    (h.2.2.2.1 i j).1.le

open Exact468

theorem exampleDomain : Domain q468_network d := by
  refine ⟨by decide,fun _ => by norm_num [d,q468_data],
    fun _ => by norm_num [d,q468_data],?_,?_,by norm_num [d,q468_data],
    fun _ => by norm_num [d,q468_data],?_⟩
  · intro i j
    change 0 < q468_theta i j ∧ q468_theta i j < 1
    unfold q468_theta
    split <;> split <;> norm_num
  · intro S _
    refine lt_of_le_of_lt
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        (fun i _ _ => by norm_num [d,q468_data])) ?_
    change (∑ _i : Fin 2, (1:ℝ)) < ∑ _j : Fin 2, (2:ℝ)
    norm_num
  · change (∑ _i : Fin 2, (1:ℝ)) + 2 * (1/2) ≤ ∑ _j : Fin 2, (2:ℝ)
    norm_num

theorem exampleStatic : Static q468_network d diag := by
  obtain ⟨_,ha,_,_,hD,hc,hs,hl⟩ := staticFeasible
  exact ⟨ha,completions,hD,fun j t ht => (hc j t ht).2,
    fun i => ⟨1,zero_le_one,hs i⟩,hl⟩

theorem rejected : ¬ ∃ s : Models,
    (∀ p, PlanGraph.Equivalent (WholeReference.model p) (s p)) ∧ Preserves s := by
  rintro ⟨s,heq,hs⟩
  obtain ⟨T,D,N,z,ht,hD,hz,hv⟩ := hs q468_network d exampleDomain diag exampleStatic
  have ub := staticUpper exampleDomain ht hD
  have reward : rewardRate d diag = 3/8 := by
    rw [show diag = q468_diagonal by
      funext i j
      exact routes i j]
    exact q468_diagonal_value
  rw [reward] at ub
  have h := ((heq q468_network).2 d accepted
    ((s q468_network).observe d z) ((s q468_network).value d z)).mpr ⟨z,hz,rfl,rfl⟩
  have e := (price h).2
  rw [hv] at e
  linarith

end Manuscript
#print axioms Manuscript.exampleDomain
#print axioms Manuscript.exampleStatic
#print axioms Manuscript.staticUpper
#print axioms Manuscript.rejected
