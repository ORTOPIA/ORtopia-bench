namespace Transfer39
open WholeReference MeasureTheory Posting
-- For the reconstructed sale kernel, randomization before the first sale
-- cannot improve a revenue threshold. This result concerns mixtures of
-- deterministic kernels. It does not identify every raw reference path law.
theorem mixtures :
    ∀ (p : GParam) (d : GInput p), (WholeReference.model p).accepts d →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (b : ℝ),
      ((∃ U : Ω → Plan p, (∀ ω, admissible d (U ω)) ∧
        Integrable (fun ω => earned d (U ω)) μ ∧ b ≤ ∫ ω, earned d (U ω) ∂μ) ↔
       ∃ y, (submitted p).feasible d y ∧ b ≤ (submitted p).value d y) := by
  intro p d hd Ω _ μ _ b
  constructor
  · rintro ⟨U,hu,hi,hb⟩
    obtain ⟨y,hy,ge⟩ := Posting.pure hd μ U hu hi
    exact ⟨y,hy,hb.trans ge⟩
  · rintro ⟨⟨u,V⟩,hy,hb⟩
    obtain ⟨hu,hv⟩ := (effective d hd u ((submitted p).value d (u,V))).1.mp ⟨V,hy,rfl⟩
    refine ⟨fun _ => u,fun _ => hu,integrable_const _,?_⟩
    simpa [integral_const,hv] using hb
end Transfer39
#print axioms Transfer39.mixtures
