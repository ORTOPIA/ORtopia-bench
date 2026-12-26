import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import PlanGraph
import GraphTransfer
import Submission
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
-- import Mathlib.MeasureTheory.Integral.Bochner
-- import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
namespace Moments
open MeasureTheory
variable {p : GParam}
abbrev V (p : GParam) := Fin p.nAsset → ℝ
abbrev Law (p : GParam) := (V p → Prop) → ℝ

/-- A public mass function denotes a Borel probability measure. Only its
    values on Borel events are specified, including the strict VaR events. -/
def presents (p : GParam) (m : Law p) (μ : Measure (V p)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ A : Set (V p), MeasurableSet A → m A = (μ A).toReal

/-- The paper specifies ν ∈ P₁(Ξ) in the paragraph after (1). The candidate
    law is arbitrary. The coupling encoder is shared by the two models. -/
structure Market (p : GParam) where
  raw : GInput p
  ν : Measure (V p)
  nominal : presents p raw.nominal ν
  first : Integrable raw.groundNorm ν
  joint : p.Coupling → Measure (V p × V p)

/-- A Gaussian market with finite covariance can use L² evidence directly. -/
def fromSecondMoment (raw : GInput p) (ν : Measure (V p))
    (hν : presents p raw.nominal ν) (h : Memℒp raw.groundNorm 2 ν)
    (joint : p.Coupling → Measure (V p × V p)) : Market p := by
  letI : IsProbabilityMeasure ν := hν.1
  exact ⟨raw,ν,hν,h.integrable (by norm_num),joint⟩

def realize (d : Market p) : GInput p :=
  {d.raw with
    borel := fun e => MeasurableSet {x | e x}
    probability := fun m => ∃ μ, presents p m μ
    finiteFirst := fun m => ∃ μ, presents p m μ ∧ Integrable d.raw.groundNorm μ
    jointProbability := fun π => IsProbabilityMeasure (d.joint π)
    finiteJointFirst := fun π =>
      Integrable (fun z => d.raw.groundNorm z.1 + d.raw.groundNorm z.2) (d.joint π)
    jointMass := fun π e => (d.joint π {z | e z.1 z.2}).toReal
    jointIntegral := fun π f => ∫ z, f z.1 z.2 ∂d.joint π}

/-- Pull back both models through the same public interpretation.
    The original feasibility, decision, and objective maps are called unchanged. -/
def interpreted (m : ModelJudge.Model (GInput p) (GPlan p) (GValue p)) :
    ModelJudge.Model (Market p) (GPlan p) (GValue p) where
  Raw := fun d => m.Raw (realize d)
  accepts := fun d => m.accepts (realize d)
  feasible := fun d => m.feasible (realize d)
  observe := fun d => m.observe (realize d)
  value := fun d => m.value (realize d)
  sense := m.sense


/-- Marginal identities on measurable sets determine pushforwards. The
    toReal conversion is injective here because the measures are finite. -/
theorem marginal {γ : Measure (V p × V p)} [IsProbabilityMeasure γ]
    (f : V p × V p → V p) (hf : Measurable f)
    (μ : Measure (V p)) (law : Law p) (reprμ : presents p law μ)
    (h : ∀ A : Set (V p), MeasurableSet A → (γ (f ⁻¹' A)).toReal = law A) :
    γ.map f = μ := by
  letI : IsProbabilityMeasure μ := reprμ.1
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply hf hA]
  exact (ENNReal.toReal_eq_toReal (measure_ne_top γ _) (measure_ne_top μ _)).mp
    ((h A hA).trans (reprμ.2 A hA))

/-- Pull back the two integrable norm functions and sum them. This works
    for arbitrary couplings and arbitrary Borel marginals, including atoms. -/
theorem finite (d : Market p) (π : p.Coupling) (law : Law p)
    (hp : (realize d).jointProbability π) (hm : (realize d).finiteFirst law)
    (h : ∀ e, (realize d).borel e →
      (realize d).jointMass π (fun a _ => e a) = law e ∧
      (realize d).jointMass π (fun _ b => e b) = (realize d).nominal e) :
    (realize d).finiteJointFirst π := by
  letI : IsProbabilityMeasure (d.joint π) := hp
  obtain ⟨μ,hμ,hi⟩ := hm
  have l : (d.joint π).map Prod.fst = μ :=
    marginal (p := p) (γ := d.joint π) Prod.fst measurable_fst μ law hμ
      (fun A hA => (h A hA).1)
  have r : (d.joint π).map Prod.snd = d.ν :=
    marginal (p := p) (γ := d.joint π) Prod.snd measurable_snd d.ν d.raw.nominal d.nominal
      (fun A hA => (h A hA).2)
  have a : Integrable d.raw.groundNorm ((d.joint π).map Prod.fst) := l.symm ▸ hi
  have b : Integrable d.raw.groundNorm ((d.joint π).map Prod.snd) := r.symm ▸ d.first
  exact (a.comp_measurable measurable_fst).add (b.comp_measurable measurable_snd)
end Moments

theorem effective (p : GParam) : PlanGraph.Equivalent
    (Moments.interpreted (gold p)) (Moments.interpreted (submitted p)) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · rintro d _ x ⟨⟨pr,m⟩,π,hp,_,marg,cost⟩
    exact ⟨x,⟨pr,m,π,hp,marg,cost⟩,rfl,rfl⟩
  · rintro d _ x ⟨pr,m,π,hp,marg,cost⟩
    have fin := Moments.finite d π x.mass hp m marg
    exact ⟨x,⟨⟨pr,m⟩,π,hp,fin,marg,cost⟩,rfl,rfl⟩
example (p : GParam) : PlanGraph.Equivalent
    (Moments.interpreted (gold p)) (Moments.interpreted (submitted p)) := effective p

end
#print axioms effective

#check effective
