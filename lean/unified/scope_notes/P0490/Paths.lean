import Bound
import Mathlib.Tactic.Linarith

/- Separate from the PlanGraph refutation. The purpose is to show exactly
   where the public-policy discrepancy lives and what that does to costs. -/
namespace Paths490
open MeasureTheory PipelineInitializationScopes
open In490 (physical ones referenceOnes)
open scoped ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option linter.unusedVariables false
noncomputable section

-- The four definitions below are copied from SelectedModel with private
-- removed in a distinct namespace. 'actualValue' checks definitional equality.
def net {p : Parameter} (s : State p) (z : ℝ) := s.1+(if h : 0<p.lead then s.2 ⟨0,h⟩ else 0)-z
def next {p : Parameter} (s : State p) (q z : ℝ) : State p :=
  (max (net s z) 0, fun i => if h : i.val+1<p.lead then s.2 ⟨i.val+1,h⟩ else q)
def periodCost {p : Parameter} (d : Input p) (s : State p) (t : Nat) (z : ℝ) : ℝ≥0∞ :=
  if t<p.lead then 0 else ENNReal.ofReal (d.holding*max (net s z) 0+d.lost*max (-net s z) 0)
def expected {p : Parameter} (d : Input p) (u : Policy p) : Nat → Nat → State p → ℝ≥0∞
  | 0, _, _ => 0
  | n+1, t, s =>
    let afterOrder := fun q : ℝ => ∫⁻ z, periodCost d s t z + expected d u n (t+1) (next s q z) ∂d.demand
    if h : t<p.horizon then ∫⁻ q, afterOrder q ∂(u.orders ⟨t,h⟩ s) else afterOrder 0

abbrev instanceP : Parameter := ⟨3,1⟩

theorem actualValue (d : Input instanceP) (u : Policy instanceP) :
    (WholeReference.model instanceP).value d u =
      expected d u 4 0 (0,fun _ => 0) := by rfl

theorem nextPhysical {p : Parameter} {s : PipelineInitializationScopes.State p}
    (hs : physical s) {q : ℝ} (hq : 0 ≤ q) (z : ℝ) : physical (next s q z) := by
  refine ⟨le_max_right _ _,?_⟩
  intro i
  dsimp [next]
  split
  · exact hs.2 _
  · exact hq

def normalized {p : Parameter} (u : Policy p) : Policy p :=
  ⟨fun t s => if physical s then u.orders t s else Measure.dirac 0⟩

theorem unchanged {p : Parameter} (u : Policy p) (t : Fin p.horizon)
    (s : PipelineInitializationScopes.State p) (hs : physical s) :
    (normalized u).orders t s = u.orders t s := by simp [normalized,hs]

theorem offDomain {p : Parameter} (u : Policy p) (t : Fin p.horizon)
    (s : PipelineInitializationScopes.State p) (hs : ¬ physical s) :
    (normalized u).orders t s = Measure.dirac 0 := by simp [normalized,hs]

theorem physicalMeasurable (p : Parameter) :
    MeasurableSet {s : PipelineInitializationScopes.State p | physical s} := by
  have he : {s : PipelineInitializationScopes.State p | physical s} =
      {s | 0 ≤ s.1} ∩ ⋂ i, {s | 0 ≤ s.2 i} := by
    ext
    simp [physical]
  rw [he]
  exact (measurableSet_le measurable_const measurable_fst).inter
    (MeasurableSet.iInter fun i =>
      by apply measurableSet_le measurable_const; exact (measurable_pi_apply i).comp measurable_snd)

theorem admissible {p : Parameter} {d : Input p} {u : Policy p}
    (hu : (WholeReference.model p).feasible d u) :
    (WholeReference.model p).feasible d (normalized u) := by
  intro t
  constructor
  · intro A hA
    have hm := @Measurable.ite (State p) ℝ≥0∞ _ _ _ _ physical (Classical.decPred _) (physicalMeasurable p) ((hu t).1 A hA)
      (measurable_const (a := (Measure.dirac (0:ℝ)) A))
    convert hm using 1
    funext s
    by_cases hs : physical s <;> simp [normalized,hs]
  · intro s
    by_cases hs : physical s
    · rw [unchanged u t s hs]
      exact (hu t).2 s
    · rw [offDomain u t s hs]
      refine ⟨inferInstanceAs (IsProbabilityMeasure (Measure.dirac (0:ℝ))),?_⟩
      change ∀ᵐ z ∂(Measure.dirac (0:ℝ)), 0 ≤ z
      rw [ae_iff]
      simp [Measure.dirac_apply,Set.indicator]

/-- Every order in the support up to a null set is nonnegative. The next
    physical state is again physical independently of realized demand.
    Equality on that domain therefore suffices at every remaining horizon. -/
theorem equalContinuation {p : Parameter} {d : Input p} {u v : Policy p}
    (hu : (WholeReference.model p).feasible d u)
    (he : ∀ t s, physical s → u.orders t s = v.orders t s)
    (n t : Nat) (s : PipelineInitializationScopes.State p) (hs : physical s) :
    expected d u n t s = expected d v n t s := by
  induction n generalizing t s with
  | zero => rfl
  | succ n ih =>
    have hk (q : ℝ) (hq : 0 ≤ q) :
        (∫⁻ z, periodCost d s t z + expected d u n (t+1) (next s q z) ∂d.demand) =
        (∫⁻ z, periodCost d s t z + expected d v n (t+1) (next s q z) ∂d.demand) := by
      apply lintegral_congr
      intro z
      rw [ih (t+1) _ (nextPhysical hs hq z)]
    simp only [expected]
    split
    · next ht =>
      rw [← he ⟨t,ht⟩ s hs]
      apply lintegral_congr_ae
      have hq : ∀ᵐ q ∂(u.orders ⟨t,ht⟩ s), 0 ≤ q := ((hu ⟨t,ht⟩).2 s).2
      exact hq.mono hk
    · exact hk 0 le_rfl

theorem sameCost {d : Input instanceP} {u : Policy instanceP}
    (hu : (WholeReference.model instanceP).feasible d u) :
    (WholeReference.model instanceP).value d u =
    (WholeReference.model instanceP).value d (normalized u) := by
  rw [actualValue,actualValue]
  exact equalContinuation hu (fun t s hs => (unchanged u t s hs).symm)
    _ _ _ ⟨le_rfl,fun _ => le_rfl⟩

theorem normalizedOnes (d : Input instanceP) :
    (WholeReference.model instanceP).feasible d (normalized (ones instanceP)) ∧
    (WholeReference.model instanceP).value d (ones instanceP) =
      (WholeReference.model instanceP).value d (normalized (ones instanceP)) :=
  ⟨admissible (referenceOnes d),sameCost (referenceOnes d)⟩

end
end Paths490
#print axioms Paths490.actualValue
#print axioms Paths490.nextPhysical
#print axioms Paths490.unchanged
#print axioms Paths490.offDomain
#print axioms Paths490.physicalMeasurable
#print axioms Paths490.admissible
#print axioms Paths490.equalContinuation
#print axioms Paths490.sameCost
#print axioms Paths490.normalizedOnes
