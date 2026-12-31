import Submission
import PlanGraph
import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/- A zero-drift, zero-variance law on continuous coordinate paths. No
orders take place at or after zero. The submitted policy still injects
positive arrivals into the first half of the lead-time interval. -/
namespace Prehistory531
open WholeReference MeasureTheory Filter
open scoped BigOperators Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

abbrev Path := C(Set.Ici (0:ℝ),ℝ)
abbrev p : Parameter := ⟨Path⟩

def canonical (w : Path) (t : ℝ) : ℝ := w ⟨max 0 t,le_max_left (0:ℝ) t⟩
def past (t : ℝ) : MeasurableSpace Path :=
  MeasurableSpace.generateFrom {e | ∃ s r : ℝ, 0 ≤ s ∧ s ≤ t ∧
    e = {w | canonical w s ≤ r}}

def cadlag (g : ℝ → ℝ) : Prop :=
  (∀ t, 0 ≤ t → ContinuousWithinAt g (Set.Ici t) t) ∧
  (∀ t, 0 < t → ∃ v, Tendsto g (𝓝[<] t) (𝓝 v))

-- For nonnegative nondecreasing controls and decreasing discount, right
-- endpoint sums are lower sums. Include the initial order as a separate atom.
def sums (g f : ℝ → ℝ) : Set ℝ := {u | ∃ (n : ℕ) (t : ℕ → ℝ),
  t 0 = 0 ∧ Monotone t ∧ u = g 0*f 0 +
    ∑ i ∈ Finset.range n, g (t (i+1)) * (f (t (i+1)) - f (t i))}

def data : Input p where
  lead := 1
  gamma := 1
  unitUp := 0
  unitDown := 0
  drift := 0
  variance := 0
  holding := fun _ => 0
  init := fun _ => 0
  brown := canonical
  cadlagNonnegativeTime := cadlag
  convex := fun g => ∀ x y a : ℝ, 0 ≤ a → a ≤ 1 →
    g (a*x+(1-a)*y) ≤ a*g x + (1-a)*g y
  piecewiseSmooth := fun g => ∃ E : Set ℝ, E.Finite ∧ ∀ t ∉ E, ContDiffAt ℝ 2 g t
  boundedSlope := fun g => ∃ M : ℝ, 0 < M ∧ ∀ t, DifferentiableAt ℝ g t → |deriv g t| ≤ M
  brownianLaw := fun m v b => m = 0 ∧ v = 0 ∧ b = canonical
  measurableAt := fun t g => @Measurable Path ℝ (past t) _ g
  halfLineIntegral := fun g => ∫ t in Set.Ici (0:ℝ), g t
  stieltjes := fun g y => sSup (sums g y)
  expectation := fun f => f 0
  finiteIncrementMean := fun g u v =>
    BddAbove (sums g (u 0)) ∧ BddAbove (sums g (v 0))

def ghost (t : ℝ) := max 0 (-t-1/2)
def policy : Plan p := ⟨fun _ => ghost,fun _ _ => 0⟩

private theorem cadlag_of_continuous {g : ℝ → ℝ} (h : Continuous g) : cadlag g :=
  ⟨fun _ _ => h.continuousWithinAt,fun t _ => ⟨g t,h.continuousWithinAt⟩⟩

theorem admitted : (model p).accepts data := by
  refine ⟨⟨?_,?_,?_,rfl,rfl,rfl⟩,⟨cadlag_of_continuous continuous_const,
    fun _ _ _ _ => le_rfl,fun _ _ => rfl⟩,?_,?_,?_,rfl,fun _ => le_rfl⟩
  · exact zero_lt_one
  · exact zero_lt_one
  · exact le_rfl
  · intro _ _ a _ _
    simp [data]
  · exact ⟨∅,Set.finite_empty,fun _ _ => contDiffAt_const⟩
  · exact ⟨1,zero_lt_one,fun t _ => by simp [data]⟩

theorem zeroOrders (t : ℝ) (ht : 0 ≤ t) : ghost t = 0 :=
  max_eq_left (by linarith)

private theorem finiteZero (g f : ℝ → ℝ) (hf : ∀ t, 0 ≤ t → f t = 0) :
    BddAbove (sums g f) := by
  refine ⟨0,?_⟩
  rintro _ ⟨n,t,h0,hm,rfl⟩
  have h (i : ℕ) : f (t i) = 0 :=
    hf _ (h0 ▸ hm (Nat.zero_le i))
  simp [h,hf 0 le_rfl]

theorem legalInSubmission : (submitted p).feasible data policy := by
  refine ⟨?_,?_,finiteZero _ _ zeroOrders,finiteZero _ _ (fun _ _ => rfl)⟩
  · intro t _
    letI := past t
    exact ⟨measurable_const,measurable_const⟩
  · intro w
    refine ⟨cadlag_of_continuous ?_,cadlag_of_continuous continuous_const⟩
    exact continuous_const.max (continuous_neg.sub continuous_const)

theorem spuriousArrival :
    (∀ w t, 0 ≤ t → policy.up w t = 0 ∧ policy.down w t = 0) ∧
    (∀ t, 0 ≤ t → t < 1/2 → 0 < policy.up 0 (t-data.lead)) := by
  refine ⟨fun _ t ht => ⟨zeroOrders t ht,rfl⟩,?_⟩
  intro t _ ht
  change 0 < max 0 (-(t-1)-1/2)
  exact lt_of_lt_of_le (by linarith) (le_max_right _ _)

theorem separation : ¬ (∀ q, PlanGraph.Equivalent (model q) (submitted q)) := by
  intro h
  obtain ⟨y,hy,e,_⟩ := ((h p).2 data admitted policy ((submitted p).value data policy)).mpr
    ⟨policy,legalInSubmission,rfl,rfl⟩
  change y = policy at e
  subst y
  have h0 := ((hy.2.1 0 (-1)).1 (by norm_num)).1
  norm_num [policy,ghost,max_def] at h0
end
end Prehistory531
#print axioms Prehistory531.admitted
#print axioms Prehistory531.zeroOrders
#print axioms Prehistory531.legalInSubmission
#print axioms Prehistory531.spuriousArrival
#print axioms Prehistory531.separation
