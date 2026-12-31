import Accepted
import ClockMix
import Tail
open scoped BigOperators Topology Classical
open LearningQueues Filter DispatchQueue468
noncomputable section
namespace Exact468
set_option maxHeartbeats 2400000
set_option maxRecDepth 8500

/- The original structured-math-1 manuscript declares a constant phase
   action at any vertex feasible (static_action, static_queue, static_C2,
   static_C3, phased_nonempty). We instantiate the diagonal vertex. There
   are no switches or random routing choices. With rate-one arrivals,
   rate-two potential services and an empty queue, uniformization gives
   P{Q_(n+1) ≥ k+1} = (P{Q_n ≥ k} + 2 P{Q_n ≥ k+2})/3 including the
   boundary k=0. Tail.lean proves the mean tends to one from below.
   ClockMix.lean mixes over Poisson(3t) exactly. These are expected
   counts, not a claim of a specific [0,1)-valued realization. -/

lemma finitePopulation (t : ℝ) (ht : 0 ≤ t) : population t ≤ t := by
  calc
    _ ≤ ∑' n, tick t n * ((n:ℝ)/3) :=
      tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (meanLinear n) (tickPos _ _))
        (popSum t) (tickMean t ht).summable
    _ = t := (tickMean t ht).tsum_eq

abbrev diag : F := cat (0:Fin 6)
abbrev Counts := ℝ → F
def completions : Counts := fun t i j => diag i j * (t - population t)
def earnings (D : Counts) (T : ℝ) : ℝ := rewardRate d (D T) / T

lemma popLimit : Tendsto population atTop (𝓝 1) := popLimitFrom meanLimit

lemma routes (i j : C) : diag i j = if i=j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [diag,cat,q468_catalogue,q468_route,Fin.ext_iff]

lemma uniform (t : ℝ) (j : C) :
    (∑ i : C, completions t i j) = t - population t := by
  simp [completions,routes]
lemma separate (t : ℝ) (i : C) :
    (∑ j : C, completions t i j) = t - population t := by
  simp [completions,routes]

lemma rateLimit (i j : C) :
    Tendsto (fun t => completions t i j / t) atTop (𝓝 (diag i j)) := by
  have hz := popLimit.div_atTop (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id)
  have h := ((tendsto_const_nhds (x := (1:ℝ))).sub hz).const_mul (diag i j)
  rw [sub_zero,mul_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  change diag i j * (1-population t/t) = diag i j * (t-population t) / t
  field_simp

/-- The original static specialization, at the level of expected counts,
    for a fixed server per class. Its observable action is derived from
    the limiting completion rates, not assumed to be the public optimizer.
    K = infinity and unit positive phase lengths are enough. -/
def ConstantDispatch (a : F) (D : Counts) : Prop :=
  0 < d.epsilon ∧ vertex d d.epsilon a ∧
  (∀ i j : C, a i j = if i=j then 1 else 0) ∧
  (∀ t i j, D t i j = a i j * (t - population t)) ∧
  (∀ i j : C, ∀ t : ℝ, 0 ≤ t → 0 ≤ D t i j ∧ D t i j ≤ d.arrival i * t) ∧
  (∀ j : C, ∀ t : ℝ, 0 ≤ t →
    (∑ i : C, D t i j) = t - population t ∧
    (∑ i : C, D t i j) ≤ t * (d.service j - d.epsilon)) ∧
  (∀ i : C, Tendsto (fun t => d.arrival i * t - ∑ j : C, D t i j) atTop (𝓝 1)) ∧
  (∀ i j : C, Tendsto (fun t => D t i j / t) atTop (𝓝 (a i j)))

theorem staticFeasible : ConstantDispatch diag completions := by
  refine ⟨by norm_num [d,q468_data],catalogueExtreme 0,routes,
    fun _ _ _ => rfl,?_,?_,?_,rateLimit⟩
  · intro i j t ht
    change 0 ≤ diag i j * (t-population t) ∧ diag i j * (t-population t) ≤ 1*t
    rw [routes]
    split <;> constructor <;> linarith [finitePopulation t ht,popPos t]
  · intro j t ht
    refine ⟨uniform _ _,?_⟩
    rw [uniform]
    change t - population t ≤ t * (2-1/2)
    linarith [popPos t]
  · intro i
    exact popLimit.congr' (eventually_of_forall (fun t => by
      change population t = 1*t - ∑ j : C, completions t i j
      rw [separate,one_mul,sub_sub_cancel]))

theorem payoffFormula (T : ℝ) :
    earnings completions T = ((3/8)*(T-population T))/T := by
  change (∑ i : Fin 2, ∑ j : Fin 2, q468_theta i j * completions T i j)/T = _
  simp only [Fin.sum_univ_two,completions,routes]
  norm_num [q468_theta]
  ring

theorem payoffBound (T : ℝ) (hT : 0 < T) :
    0 ≤ earnings completions T ∧ earnings completions T ≤ 3/8 := by
  rw [payoffFormula]
  exact ⟨div_nonneg (mul_nonneg (by norm_num)
    (sub_nonneg.mpr (finitePopulation T hT.le))) hT.le,
    (div_le_iff hT).mpr (by linarith [popPos T])⟩

theorem staticConflict (T : ℝ) (hT : 0 < T) :
    ∀ x : F, ¬ PlanGraph.Reachable (WholeReference.model q468_network) d x
      (earnings completions T) :=
  objectiveExcludes (by linarith [(payoffBound T hT).2])

theorem staticWitness :
    (WholeReference.model q468_network).accepts d ∧
    ∃ a D, ConstantDispatch a D ∧
      ∀ T : ℝ, 0 < T → 0 ≤ earnings D T ∧ earnings D T ≤ 3/8 ∧
        ∀ x : F, ¬ PlanGraph.Reachable (WholeReference.model q468_network)
          d x (earnings D T) :=
  ⟨accepted,diag,completions,staticFeasible,fun T ht =>
    ⟨(payoffBound T ht).1,(payoffBound T ht).2,staticConflict T ht⟩⟩

end Exact468
#print axioms Exact468.popLimit
#print axioms Exact468.finitePopulation
#print axioms Exact468.staticFeasible
#print axioms Exact468.payoffFormula
#print axioms Exact468.payoffBound
#print axioms Exact468.staticConflict
#print axioms Exact468.staticWitness
