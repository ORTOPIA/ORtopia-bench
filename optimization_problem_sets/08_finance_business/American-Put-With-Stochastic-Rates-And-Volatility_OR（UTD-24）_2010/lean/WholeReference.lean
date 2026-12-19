import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Exp

namespace WholeReference
set_option autoImplicit false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
open scoped BigOperators

-- P0534 · 采用全观测离散时间原问题，日期包括初始日及到期日，可从不行权。共同给定风险中性路径律、其期望算子及三项观测生成的自然滤过。不另行推导连续时间市场参数或判定期望的存在性。在期望有定义的范围比较收益，Payoff 容纳定义域允许的扩展值。行权收益保留符号，贴现只用此前利率。
structure Parameter where
  nDate : Nat
  World : Type
  Payoff : Type

structure Input (p : Parameter) where
  step : ℝ
  strike : ℝ
  spot : (p.World → ((Fin p.nDate) → ℝ))
  variance : (p.World → ((Fin p.nDate) → ℝ))
  shortRate : (p.World → ((Fin p.nDate) → ℝ))
  measurable : ((Fin p.nDate) → ((p.World → Prop) → Prop))
  expectation : ((p.World → ℝ) → p.Payoff)
  observedFiltration : ((p.World → ((Fin p.nDate) → ℝ)) → ((p.World → ((Fin p.nDate) → ℝ)) → ((p.World → ((Fin p.nDate) → ℝ)) → (((Fin p.nDate) → ((p.World → Prop) → Prop)) → Prop))))
  riskNeutralLaw : ((p.World → ((Fin p.nDate) → ℝ)) → ((p.World → ((Fin p.nDate) → ℝ)) → ((p.World → ((Fin p.nDate) → ℝ)) → (((p.World → ℝ) → p.Payoff) → Prop))))

structure Plan (p : Parameter) where
  exercise : (p.World → ((Fin p.nDate) → Prop))

abbrev Value (p : Parameter) := p.Payoff

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d =>
    ((p.nDate ≥ 2) ∧ (d.step > 0)) ∧
    (∀ v0 : p.World, (∀ v1 : (Fin p.nDate), ((d.variance v0 v1) ≥ 0))) ∧
    (∀ v0 : p.World, (∀ v1 : p.World, (∀ v2 : (Fin p.nDate), (((Fin.val v2) = 0) → (((d.spot v0 v2) = (d.spot v1 v2)) ∧ ((d.variance v0 v2) = (d.variance v1 v2)) ∧ ((d.shortRate v0 v2) = (d.shortRate v1 v2))))))) ∧
    (d.observedFiltration d.spot d.variance d.shortRate d.measurable) ∧
    (d.riskNeutralLaw d.spot d.variance d.shortRate d.expectation)
  feasible := fun d x =>
    (∀ v0 : p.World, (∀ v1 : (Fin p.nDate), (∀ v2 : (Fin p.nDate), (((x.exercise v0 v1) ∧ (x.exercise v0 v2)) → (v1 = v2))))) ∧
    (∀ v0 : (Fin p.nDate), (d.measurable v0 (fun v1 : p.World => (x.exercise v1 v0)))) ∧
    (∀ v0 : (Fin p.nDate), (∀ v1 : p.World, (∀ v2 : p.World, ((∀ v3 : (Fin p.nDate), ((v3 ≤ v0) → (((d.spot v1 v3) = (d.spot v2 v3)) ∧ ((d.variance v1 v3) = (d.variance v2 v3)) ∧ ((d.shortRate v1 v3) = (d.shortRate v2 v3))))) → ((x.exercise v1 v0) ↔ (x.exercise v2 v0))))))
  observe := fun _ x => x
  value := fun d x =>
    (d.expectation (fun v0 : p.World => (∑ v1 : (Fin p.nDate), (if (x.exercise v0 v1) then ((Real.exp ((-d.step) * (∑ v2 : (Fin p.nDate), (if (v2 < v1) then (d.shortRate v0 v2) else 0)))) * (d.strike - (d.spot v0 v1))) else 0))))
  sense := .max

end
end WholeReference
