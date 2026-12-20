import Mathlib

/-! The frozen models use the same physical path construction. The first section checks finite truncation and possibly infinite costs; BeliefHistory below constructs measurable matched decision kernels at all decision dates. -/
namespace P0540
open MeasureTheory Filter
open scoped ENNReal BigOperators Topology
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
variable (cost : ℕ → Ω → ℝ≥0∞) (hc : ∀ t, Measurable (cost t))

def truncated (n : ℕ) := ∫⁻ w, ∑ t ∈ Finset.range n, cost t w ∂μ
def total := ∫⁻ w, ∑' t, cost t w ∂μ

theorem finiteSum (n : ℕ) : truncated μ cost n = ∑ t ∈ Finset.range n, ∫⁻ w, cost t w ∂μ :=
  lintegral_finset_sum _ (fun t _ => hc t)

theorem reachableCost : Tendsto (truncated μ cost) atTop (𝓝 (total μ cost)) := by
  have eq : truncated μ cost = _ := funext (finiteSum μ cost hc)
  rw [eq, total, lintegral_tsum (fun t => (hc t).aemeasurable)]
  exact ENNReal.tendsto_nat_tsum _

theorem increasing : Monotone (truncated μ cost) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [finiteSum μ cost hc, Finset.sum_range_succ]
  exact le_self_add

theorem infiniteCostAllowed : (∑' _ : ℕ, (1 : ℝ≥0∞)) = ∞ :=
  ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

#print axioms reachableCost
#print axioms increasing
end
end P0540

namespace BeliefHistory
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
noncomputable section
variable {H I X A Ω : Type*} [MeasurableSpace H] [MeasurableSpace I]
    [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace Ω]

theorem matchPair [StandardBorelSpace A] [Nonempty A]
    (joint : Measure (I × A)) [IsFiniteMeasure joint] :
    ∃ δ : kernel I A, IsMarkovKernel δ ∧
      ∀ D : Set I, MeasurableSet D → ∀ E : Set A, MeasurableSet E →
        ∫⁻ i in D, δ i E ∂joint.fst = joint (D ×ˢ E) := by
  refine ⟨joint.condKernel, inferInstance, ?_⟩
  intro D hD E hE
  rw [← Measure.compProd_apply_prod hD hE, Measure.compProd_fst_condKernel]

theorem implement (F : H → I) (hF : Measurable F) (δ : kernel I A) [IsMarkovKernel δ] :
    ∃ π : kernel H A, IsMarkovKernel π ∧ ∀ h E, π h E = δ (F h) E :=
  ⟨ProbabilityTheory.kernel.comap δ F hF, inferInstance, fun _ _ => rfl⟩

theorem filterStage [Nonempty X] [StandardBorelSpace X]
    (joint : Measure (I × X)) [IsFiniteMeasure joint] (cost : I × X → ℝ≥0∞)
    (hc : Measurable cost) :
    (∫⁻ w, cost w ∂joint) = ∫⁻ i, ∫⁻ x, cost (i,x) ∂joint.condKernel i ∂joint.fst := by
  calc
    _ = ∫⁻ w, cost w ∂(joint.fst ⊗ₘ joint.condKernel) := by rw [Measure.compProd_fst_condKernel]
    _ = _ := Measure.lintegral_compProd hc

-- This is used for the belief update when a different posterior version is selected.
theorem nullVersion (m : Measure I) (u v : I → X) (h : u =ᵐ[m] v) :
    Measure.map u m = Measure.map v m := Measure.map_congr h

-- Each product extends the prefix with the given next-step transition; it is independent of a
-- choice of conditional representation of the previous prefix.
theorem nextPrefix {m n : Measure I} (h : m = n) (u : kernel I A) :
    m ⊗ₘ u = n ⊗ₘ u := congrArg (fun m : Measure I => m ⊗ₘ u) h

section FixedPrior
variable {Hist : ℕ → Type*} [∀ t, MeasurableSpace (Hist t)]
variable {Act : Type*} [MeasurableSpace Act] [Nonempty Act] [StandardBorelSpace Act]

abbrev Matched (j : (t : ℕ) → Measure (Hist t × Act)) (δ : (t : ℕ) → kernel (Hist t) Act) :=
  ∀ t, IsMarkovKernel (δ t) ∧ ∀ D : Set (Hist t), MeasurableSet D →
    ∀ E : Set Act, MeasurableSet E → ∫⁻ i in D, δ t i E ∂(j t).fst = j t (D ×ˢ E)

theorem everyPolicy (j : (t : ℕ) → Measure (Hist t × Act)) [∀ t, IsFiniteMeasure (j t)] :
    ∃ δ, Matched j δ := by
  choose δ hδ using fun t => matchPair (j t)
  exact ⟨δ, hδ⟩

theorem scoredPolicies (j : (t : ℕ) → Measure (Hist t × Act)) [∀ t, IsFiniteMeasure (j t)]
    (P : Measure Ω) (cost : ℕ → Ω → ℝ≥0∞) (hc : ∀ t, Measurable (cost t)) (value : ℝ≥0∞) :
    (∫⁻ ω, ∑' t, cost t ω ∂P) = value ↔
      ∃ δ, Matched j δ ∧ (∑' t, (∫⁻ ω, cost t ω ∂P)) = value := by
  rw [lintegral_tsum (fun t => (hc t).aemeasurable)]
  exact ⟨fun h => ⟨(everyPolicy j).choose,(everyPolicy j).choose_spec,h⟩,fun ⟨_,_,h⟩ => h⟩

/-- With fixed history/action laws, factor each law without changing the
    summed stage costs. The right side evaluates the actual chosen kernels.
    This statement concerns the given marginals, with no claim of optimality. -/
theorem scoredHistoryKernels (j : (t : ℕ) → Measure (Hist t × Act))
    [∀ t, IsFiniteMeasure (j t)] (cost : (t : ℕ) → Hist t × Act → ℝ≥0∞)
    (hc : ∀ t, Measurable (cost t)) (value : ℝ≥0∞) :
    (∑' t, ∫⁻ w, cost t w ∂(j t)) = value ↔
    ∃ δ : (t : ℕ) → kernel (Hist t) Act, (∀ t, IsMarkovKernel (δ t)) ∧
      (∀ t, (j t).fst ⊗ₘ δ t = j t) ∧
      (∑' t, ∫⁻ i, ∫⁻ a, cost t (i,a) ∂(δ t i) ∂(j t).fst) = value := by
  constructor
  · intro h
    refine ⟨fun t => (j t).condKernel, fun t => inferInstance,
      fun t => Measure.compProd_fst_condKernel (j t), ?_⟩
    refine Eq.trans (tsum_congr fun t => ?_) h
    exact (filterStage (j t) (cost t) (hc t)).symm
  · rintro ⟨δ, mark, joint, h⟩
    refine Eq.trans (tsum_congr fun t => ?_) h
    letI : IsMarkovKernel (δ t) := mark t
    calc
      _ = ∫⁻ w, cost t w ∂((j t).fst ⊗ₘ δ t) := by rw [joint t]
      _ = _ := Measure.lintegral_compProd (hc t)
#print axioms scoredHistoryKernels

end FixedPrior
-- Existence of an actual path probability already supplies a nonempty action type;
-- a globally nonempty action space need not be imposed as a separate model input.
theorem actionNonempty (joint : Measure (I × A)) [IsProbabilityMeasure joint] : Nonempty A := by
  by_contra hn
  have un : (Set.univ : Set (I × A)) = ∅ := Set.eq_empty_iff_forall_not_mem.mpr (fun ia _ => hn ⟨ia.2⟩)
  have h1 := measure_univ (μ := joint)
  rw [un,measure_empty] at h1
  exact zero_ne_one h1

theorem pathMatch [StandardBorelSpace A] (joint : Measure (I × A)) [IsProbabilityMeasure joint] :
    ∃ δ : kernel I A, IsMarkovKernel δ ∧
      ∀ D : Set I, MeasurableSet D → ∀ E : Set A, MeasurableSet E →
        ∫⁻ i in D, δ i E ∂joint.fst = joint (D ×ˢ E) := by
  letI : Nonempty A := actionNonempty joint
  exact matchPair joint

#print axioms pathMatch
#print axioms matchPair
#print axioms implement
#print axioms filterStage
#print axioms nullVersion
#print axioms scoredPolicies
end
end BeliefHistory
