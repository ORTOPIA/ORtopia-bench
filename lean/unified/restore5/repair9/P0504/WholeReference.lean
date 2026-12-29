import ModelJudge
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Exp

namespace WholeReference
set_option autoImplicit false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
open scoped BigOperators ENNReal
open MeasureTheory

-- P0504 · 按式 (13) 比较固定系统规模下各类累计服务过程，采用定义 2 允许的可分配和预见性策略。共享连通网络、重载分类、更新过程、全 σ 代数可测性与路径增长的定义。连续性及折现积分只取非负时间域，期望为扩展非负实数，不检验重交通极限定理。
structure Parameter where
  nJob : Nat
  nResource : Nat
  Omega : Type
  events : MeasurableSpace Omega

structure Input (p : Parameter) where
  scale : Nat
  discount : ℝ
  holding : ((Fin p.nJob) → ℝ)
  needs : ((Fin p.nResource) → ((Fin p.nJob) → Prop))
  heavy : ((Fin p.nResource) → Prop)
  initial : ((Fin p.nJob) → (p.Omega → Int))
  arrivals : ((Fin p.nJob) → (p.Omega → (ℝ → Int)))
  completions : ((Fin p.nJob) → (p.Omega → (ℝ → Int)))
  renewalTime : ((Fin p.nJob) → (p.Omega → (Int → ℝ)))
  measurable : ((p.Omega → ℝ) → Prop)
  continuousPath : ((ℝ → ℝ) → Prop)
  increasesAt : ((ℝ → ℝ) → (ℝ → Prop))
  law : @Measure p.Omega p.events

structure Plan (p : Parameter) where
  service : ((Fin p.nJob) → (p.Omega → (ℝ → ℝ)))

abbrev Value (_ : Parameter) := ℝ≥0∞

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d =>
    letI := p.events
    IsProbabilityMeasure d.law ∧
    ((d.scale > 0) ∧ (d.discount > 0) ∧ (p.nJob > 0) ∧ (∃ v0 : (Fin p.nResource), (d.heavy v0))) ∧
    (∀ v0 : (Fin p.nJob), (((d.holding v0) > 0) ∧ (∃ v1 : (Fin p.nResource), (d.needs v1 v0)) ∧ (∀ v1 : p.Omega, (((d.initial v0 v1) ≥ 0) ∧ ((d.arrivals v0 v1 0) = 0) ∧ ((d.completions v0 v1 0) = 0))))) ∧
    (∀ v0 : (Fin p.nResource), (∃ v1 : (Fin p.nJob), (d.needs v0 v1))) ∧
    (∀ v0 : (Fin p.nResource), (∀ v1 : (Fin p.nResource), ((v0 ≠ v1) → (∃ v2 : (Fin p.nJob), ((d.needs v0 v2) ∧ (¬ (d.needs v1 v2))))))) ∧
    (∀ v0 : (Fin p.nJob), (∀ v1 : (Fin p.nJob), ((∃ v2 : (Fin p.nResource), ((d.needs v2 v0) ∧ (d.needs v2 v1))) → ((∀ v2 : (Fin p.nResource), ((d.needs v2 v0) → (d.needs v2 v1))) ∨ (∀ v2 : (Fin p.nResource), ((d.needs v2 v1) → (d.needs v2 v0)))))))
  feasible := fun d x =>
    (∀ v0 : (Fin p.nJob), (∀ v1 : ℝ, ((v1 ≥ 0) → (d.measurable (fun v2 : p.Omega => (x.service v0 v2 v1)))))) ∧
    (∀ v0 : p.Omega, (∀ v1 : (Fin p.nJob), (((x.service v1 v0 0) = 0) ∧ (d.continuousPath (x.service v1 v0)) ∧ (∀ v2 : ℝ, (∀ v3 : ℝ, (((0 ≤ v2) ∧ (v2 ≤ v3)) → ((x.service v1 v0 v2) ≤ (x.service v1 v0 v3)))))))) ∧
    (∀ v0 : p.Omega, (∀ v1 : (Fin p.nResource), (((0 - (∑ v2 : (Fin p.nJob), (if (d.needs v1 v2) then (x.service v2 v0 0) else 0))) = 0) ∧ (d.continuousPath (fun v2 : ℝ => (v2 - (∑ v3 : (Fin p.nJob), (if (d.needs v1 v3) then (x.service v3 v0 v2) else 0))))) ∧ (∀ v2 : ℝ, (∀ v3 : ℝ, (((0 ≤ v2) ∧ (v2 ≤ v3)) → ((v2 - (∑ v4 : (Fin p.nJob), (if (d.needs v1 v4) then (x.service v4 v0 v2) else 0))) ≤ (v3 - (∑ v4 : (Fin p.nJob), (if (d.needs v1 v4) then (x.service v4 v0 v3) else 0)))))))))) ∧
    (∀ v0 : p.Omega, (∀ v1 : ℝ, ((v1 ≥ 0) → (∀ v2 : (Fin p.nJob), (((((d.initial v2 v0) + (d.arrivals v2 v0 v1)) - (d.completions v2 v0 (x.service v2 v0 v1))) ≥ 0) ∧ ((d.renewalTime v2 v0 (d.completions v2 v0 (x.service v2 v0 v1))) ≤ (x.service v2 v0 v1)) ∧ ((x.service v2 v0 v1) < (d.renewalTime v2 v0 ((d.completions v2 v0 (x.service v2 v0 v1)) + 1)))))))) ∧
    (∀ v0 : p.Omega, (∀ v1 : ℝ, ((v1 ≥ 0) → (∀ v2 : (Fin p.nResource), ((d.heavy v2) → ((d.increasesAt (fun v3 : ℝ => (v3 - (∑ v4 : (Fin p.nJob), (if (d.needs v2 v4) then (x.service v4 v0 v3) else 0)))) v1) ↔ ((∑ v3 : (Fin p.nJob), (if (d.needs v2 v3) then (((d.initial v3 v0) + (d.arrivals v3 v0 v1)) - (d.completions v3 v0 (x.service v3 v0 v1))) else 0)) = 0)))))))
  observe := fun _ x => x
  value := fun d x =>
    letI := p.events
    ∑ v0 : Fin p.nJob, ENNReal.ofReal (d.holding v0) *
      (∫⁻ v1, (∫⁻ v2 in Set.Ici (0:ℝ), ENNReal.ofReal (((Real.exp ((-d.discount) * v2)) * (↑((((d.initial v0 v1) + (d.arrivals v0 v1 (((↑(d.scale) : ℝ) ^ (2 : Nat)) * v2))) - (d.completions v0 v1 (x.service v0 v1 (((↑(d.scale) : ℝ) ^ (2 : Nat)) * v2))))) : ℝ)) / (↑(d.scale) : ℝ))) ∂d.law)
  sense := .min

end
end WholeReference
