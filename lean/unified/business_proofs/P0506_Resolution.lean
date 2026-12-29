import Business

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Business0506
open MeasureTheory WholeReference RegularVersion
open scoped BigOperators ENNReal

/- The second task in the statement concerns the actual finite network.
   We can witness the omission without solving either optimization problem.
   All we use about the renewal primitives is that they are counts and
   have no arrivals or potential completions at time zero. -/
structure Network (W : Type) [MeasurableSpace W] where
  nc : ℕ
  nj : ℕ
  nk : ℕ
  buffer : Fin nj → Fin nc
  server : Fin nj → Fin nk
  scale : ℝ
  scale_ge : 1 ≤ scale
  discount : ℝ
  positive : 0 < discount
  h : Fin nc → ℝ
  charge : ∀ i, 0 < h i
  law : Measure W
  prob : IsProbabilityMeasure law
  arrivals : Fin nc → W → ℝ → ℕ
  service : Fin nj → W → ℝ → ℕ
  empty : ∀ i w, arrivals i w 0 = 0
  noService : ∀ j w, service j w 0 = 0

variable {W : Type} [MeasurableSpace W]
abbrev Effort (q : Network W) := Fin q.nj → W → ℝ → ℝ

def idle (q : Network W) : Effort q := fun _ _ _ => 0

def slack (q : Network W) (T : Effort q) (k : Fin q.nk) (w : W) (s : ℝ) : ℝ :=
  s - ∑ j, if q.server j = k then T j w s else 0

def population (q : Network W) (T : Effort q) (i : Fin q.nc) (w : W) (s : ℝ) : ℝ :=
  (q.arrivals i w s : ℝ) -
    ∑ j, if q.buffer j = i then (q.service j w (T j w s) : ℝ) else 0

def schedule (q : Network W) (T : Effort q) : Prop :=
  (∀ j, Measurable (fun z : W × ℝ => T j z.1 z.2)) ∧
  (∀ j w, T j w 0 = 0 ∧ ∀ s t, 0 ≤ s → s ≤ t →
    T j w s ≤ T j w t ∧ T j w t - T j w s ≤ t - s) ∧
  (∀ k w, slack q T k w 0 = 0 ∧ Continuous (slack q T k w) ∧ Monotone (slack q T k w)) ∧
  (∀ i w, population q T i w 0 = 0 ∧ ∀ s, 0 ≤ s → 0 ≤ population q T i w s) ∧
  (∀ j w s t, 0 ≤ s → s ≤ t →
    (∀ u, s ≤ u → u < t → population q T (q.buffer j) w u = 0) → T j w t = T j w s)

def finiteCost (q : Network W) (T : Effort q) : ℝ≥0∞ :=
  ∫⁻ w, (∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal
    (Real.exp (-q.discount * t) *
      ∑ i, q.h i * (population q T i w (q.scale ^ 2 * t) / q.scale))) ∂q.law

theorem idlePopulation (q : Network W) (i : Fin q.nc) (w : W) (s : ℝ) :
    population q (idle q) i w s = (q.arrivals i w s : ℝ) := by
  simp [population, idle, q.noService]

theorem idleFeasible (q : Network W) : schedule q (idle q) := by
  refine ⟨fun _ => measurable_const, ?_, ?_, ?_, fun _ _ _ _ _ _ _ => rfl⟩
  · intro j w
    refine ⟨rfl, ?_⟩
    intro s t _ h
    exact ⟨le_rfl, by simpa [idle] using sub_nonneg.mpr h⟩
  · intro k w
    have hs : slack q (idle q) k w = id := by
      funext s
      simp [slack, idle]
    rw [hs]
    exact ⟨rfl, continuous_id, monotone_id⟩
  · intro i w
    exact ⟨by simp [idlePopulation, q.empty], fun s _ => by rw [idlePopulation]; exact Nat.cast_nonneg _⟩

theorem idleCost (q : Network W) :
    finiteCost q (idle q) =
      ∫⁻ w, (∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal
        (Real.exp (-q.discount * t) *
          ∑ i, q.h i * ((q.arrivals i w (q.scale ^ 2 * t) : ℝ) / q.scale))) ∂q.law := by
  simp only [finiteCost, idlePopulation]

/- Bind the diagnosis to both the current public observation and its
   actual objective, before any projection or reporting conversion. -/
theorem submittedDiffusion (p : GParam) (d : GInput p) (x : (submitted p).Raw d) :
    (submitted p).observe d x = x ∧
    (submitted p).value d x =
      d.expect x.space (fun w => d.integral (fun t =>
        if t ≥ 0 then Real.exp (-(d.discount * t)) *
          ∑ i, d.holding i * (d.brownian x.space i w t +
            ∑ j, d.matrix i j * x.control j w t)
        else 0)) := by
  exact ⟨rfl, rfl⟩

/- The two objectives are explicitly requested separately. A finite
   schedule and a Brownian workload control are distinct decisions. -/
abbrev Decision (p : GParam) (q : Network W) := Sum (GPlan p) (Effort q)

def allTasks (p : GParam) (q : Network W) (d : GInput p) (cost : p.Cost ≃ ℝ≥0∞)
    (action : Decision p q) (v : ℝ≥0∞) : Prop :=
  match action with
  | Sum.inl x => PlanGraph.Reachable (model p) d x (cost.symm v)
  | Sum.inr T => schedule q T ∧ finiteCost q T = v

def declared (p : GParam) (q : Network W) (d : GInput p) (cost : p.Cost ≃ ℝ≥0∞)
    (action : Decision p q) (v : ℝ≥0∞) : Prop :=
  ∃ x : (submitted p).Raw d, (submitted p).feasible d x ∧
    Sum.inl ((submitted p).observe d x) = action ∧ cost ((submitted p).value d x) = v

theorem missingSchedule (p : GParam) (q : Network W) (d : GInput p) (cost : p.Cost ≃ ℝ≥0∞) :
    allTasks p q d cost (.inr (idle q)) (finiteCost q (idle q)) ∧
    ¬ declared p q d cost (.inr (idle q)) (finiteCost q (idle q)) := by
  refine ⟨⟨idleFeasible q, rfl⟩, ?_⟩
  rintro ⟨x, hx, e, _⟩
  rw [(submittedDiffusion p d x).1] at e
  cases e

/- Even forgetting the task distinction, reading a zero finite effort
   path literally as zero Brownian control fails when a driving
   coordinate can be negative with positive probability at time 1. -/
theorem zeroControlImpossible (p : GParam) [MeasurableSpace p.Omega]
    (a : Data p) (x : GPlan (enlarged p)) (i : Fin p.nAxis)
    (negative : ¬ (∀ᵐ w ∂(a.law x.space.1), 0 ≤ a.raw.brownian x.space.1 i w 1))
    (zero : ∀ j w, x.control j w 1 = 0) :
    ¬ (submitted (enlarged p)).feasible (decode a) x := by
  intro hx
  apply negative
  have good : ∀ᵐ w ∂(a.law x.space.1), _ := hx.2
  exact good.mono (fun w hw => by
    have h := ((hw i).2.2 1 zero_le_one).1
    simpa only [decode, zero, mul_zero, Finset.sum_const_zero, add_zero] using h)
end Business0506
end
#print axioms Business0506.idleFeasible
#print axioms Business0506.idleCost
#print axioms Business0506.submittedDiffusion
#print axioms Business0506.missingSchedule
#print axioms Business0506.zeroControlImpossible
