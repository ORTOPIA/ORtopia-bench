import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

namespace WholeReference
set_option autoImplicit false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable

-- P0531 · 上调与下调为适应布朗历史的非负非减累计过程，负时刻取零。上调延迟入库、下调立即生效。共享半轴积分、含零时刻初始增量的 Stieltjes 积分和折现总调节量期望有限性原语。库存允许为负，未额外限制单位调整费的正负。
structure Parameter where
  World : Type

structure Input (p : Parameter) where
  lead : ℝ
  gamma : ℝ
  unitUp : ℝ
  unitDown : ℝ
  drift : ℝ
  variance : ℝ
  holding : (ℝ → ℝ)
  init : (ℝ → ℝ)
  brown : (p.World → (ℝ → ℝ))
  cadlagNonnegativeTime : ((ℝ → ℝ) → Prop)
  convex : ((ℝ → ℝ) → Prop)
  piecewiseSmooth : ((ℝ → ℝ) → Prop)
  boundedSlope : ((ℝ → ℝ) → Prop)
  brownianLaw : (ℝ → (ℝ → ((p.World → (ℝ → ℝ)) → Prop)))
  measurableAt : (ℝ → ((p.World → ℝ) → Prop))
  halfLineIntegral : ((ℝ → ℝ) → ℝ)
  stieltjes : ((ℝ → ℝ) → ((ℝ → ℝ) → ℝ))
  expectation : ((p.World → ℝ) → ℝ)
  finiteIncrementMean : ((ℝ → ℝ) → ((p.World → (ℝ → ℝ)) → ((p.World → (ℝ → ℝ)) → Prop)))

structure Plan (p : Parameter) where
  up : (p.World → (ℝ → ℝ))
  down : (p.World → (ℝ → ℝ))

abbrev Value (_ : Parameter) := ℝ

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d =>
    ((d.lead > 0) ∧ (d.gamma > 0) ∧ (d.variance ≥ 0) ∧ (d.brownianLaw d.drift d.variance d.brown)) ∧
    ((d.cadlagNonnegativeTime d.init) ∧ (∀ v0 : ℝ, ((v0 ≥ 0) → (∀ v1 : ℝ, ((v1 ≥ v0) → ((d.init v0) ≤ (d.init v1)))))) ∧ (∀ v0 : ℝ, ((v0 ≥ d.lead) → ((d.init v0) = (d.init d.lead))))) ∧
    ((d.convex d.holding) ∧ (d.piecewiseSmooth d.holding) ∧ (d.boundedSlope d.holding) ∧ ((d.holding 0) = 0) ∧ (∀ v0 : ℝ, ((d.holding v0) ≥ 0)))
  feasible := fun d x =>
    (∀ v0 : ℝ, ((v0 ≥ 0) → ((d.measurableAt v0 (fun v1 : p.World => (x.up v1 v0))) ∧ (d.measurableAt v0 (fun v1 : p.World => (x.down v1 v0)))))) ∧
    (∀ v0 : p.World, (∀ v1 : ℝ, (((v1 < 0) → (((x.up v0 v1) = 0) ∧ ((x.down v0 v1) = 0))) ∧ ((v1 ≥ 0) → (((x.up v0 v1) ≥ 0) ∧ ((x.down v0 v1) ≥ 0) ∧ (∀ v2 : ℝ, ((v2 ≥ v1) → (((x.up v0 v2) ≥ (x.up v0 v1)) ∧ ((x.down v0 v2) ≥ (x.down v0 v1)))))))))) ∧
    (d.finiteIncrementMean (fun v0 : ℝ => (Real.exp ((-d.gamma) * v0))) x.up x.down)
  observe := fun _ x => x
  value := fun d x =>
    (d.expectation (fun v0 : p.World => (((d.halfLineIntegral (fun v1 : ℝ => ((Real.exp ((-d.gamma) * v1)) * (d.holding ((((d.init v1) + (x.up v0 (v1 - d.lead))) - (x.down v0 v1)) + (d.brown v0 v1)))))) + (d.unitUp * (d.stieltjes (fun v1 : ℝ => (Real.exp ((-d.gamma) * v1))) (x.up v0)))) + (d.unitDown * (d.stieltjes (fun v1 : ℝ => (Real.exp ((-d.gamma) * v1))) (x.down v0))))))
  sense := .min

end
end WholeReference
