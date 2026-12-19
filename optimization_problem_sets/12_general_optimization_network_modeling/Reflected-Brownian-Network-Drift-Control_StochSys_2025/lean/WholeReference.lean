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

-- P0530 · 对全状态可测静态反馈策略评测。上游路由系数置零，含无下游情形。采用关停比例推出的有序区间、负漂移及零边界费用。共享布朗运动与反射解算子，显式核对协方差、反射状态方程、调节过程及其增量支撑；期望及积分限于定义良好的成本。
structure Parameter where
  World : Type
  nBuffer : Nat

structure Input (p : Parameter) where
  upstream : (Fin p.nBuffer)
  routing : ((Fin p.nBuffer) → ℝ)
  eta : ((Fin p.nBuffer) → ℝ)
  beta : ((Fin p.nBuffer) → ℝ)
  initial : ((Fin p.nBuffer) → ℝ)
  hold : ((Fin p.nBuffer) → ℝ)
  ctrlCost : ((Fin p.nBuffer) → ℝ)
  serviceSCV : ((Fin p.nBuffer) → ℝ)
  serviceRate : ℝ
  arrivalSCV : ℝ
  discountRate : ℝ
  cov : ((Fin p.nBuffer) → ((Fin p.nBuffer) → ℝ))
  positiveDefinite : (((Fin p.nBuffer) → ((Fin p.nBuffer) → ℝ)) → Prop)
  brownian : (((Fin p.nBuffer) → ((Fin p.nBuffer) → ℝ)) → ((p.World → (ℝ → ((Fin p.nBuffer) → ℝ))) → Prop))
  noise : (p.World → (ℝ → ((Fin p.nBuffer) → ℝ)))
  stateOf : ((((Fin p.nBuffer) → ℝ) → ((Fin p.nBuffer) → ℝ)) → (p.World → (ℝ → ((Fin p.nBuffer) → ℝ))))
  pushOf : ((((Fin p.nBuffer) → ℝ) → ((Fin p.nBuffer) → ℝ)) → (p.World → (ℝ → ((Fin p.nBuffer) → ℝ))))
  measurablePolicy : ((((Fin p.nBuffer) → ℝ) → ((Fin p.nBuffer) → ℝ)) → Prop)
  continuousPath : ((ℝ → ℝ) → Prop)
  nonanticipating : ((p.World → (ℝ → ((Fin p.nBuffer) → ℝ))) → Prop)
  incrementMass : ((ℝ → ℝ) → ((ℝ → Prop) → ℝ))
  almostSure : ((p.World → Prop) → Prop)
  expectation : ((p.World → ℝ) → ℝ)
  integral : (ℝ → ((ℝ → ℝ) → ℝ))
  halfLineIntegral : ((ℝ → ℝ) → ℝ)

structure Plan (p : Parameter) where
  action : (((Fin p.nBuffer) → ℝ) → ((Fin p.nBuffer) → ℝ))

abbrev Value (_ : Parameter) := ℝ

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d =>
    ((p.nBuffer ≥ 1) ∧ (d.discountRate > 0) ∧ (d.serviceRate > 0) ∧ (d.arrivalSCV ≥ 0)) ∧
    (∀ v0 : (Fin p.nBuffer), (((d.initial v0) ≥ 0) ∧ ((d.eta v0) ≥ 0) ∧ ((d.beta v0) ≥ 0) ∧ ((d.hold v0) ≥ 0) ∧ ((d.ctrlCost v0) ≥ 0) ∧ ((d.serviceSCV v0) ≥ 0))) ∧
    (((d.routing d.upstream) = 0) ∧ (∀ v0 : (Fin p.nBuffer), ((v0 ≠ d.upstream) → ((d.routing v0) > 0))) ∧ ((p.nBuffer > 1) → ((∑ v0 : (Fin p.nBuffer), (d.routing v0)) = 1))) ∧
    ((d.cov d.upstream d.upstream) = (d.serviceRate * ((d.serviceSCV d.upstream) + d.arrivalSCV))) ∧
    (∀ v0 : (Fin p.nBuffer), ((v0 ≠ d.upstream) → (((d.cov d.upstream v0) = (((-d.serviceRate) * (d.routing v0)) * (d.serviceSCV d.upstream))) ∧ ((d.cov v0 d.upstream) = (d.cov d.upstream v0)) ∧ ((d.cov v0 v0) = (d.serviceRate * ((((d.routing v0) * (1 - (d.routing v0))) + (((d.routing v0) ^ (2 : Nat)) * (d.serviceSCV d.upstream))) + ((d.routing v0) * (d.serviceSCV v0)))))))) ∧
    (∀ v0 : (Fin p.nBuffer), (∀ v1 : (Fin p.nBuffer), (((v0 ≠ d.upstream) ∧ (v1 ≠ d.upstream) ∧ (v1 ≠ v0)) → ((d.cov v0 v1) = (((d.serviceRate * (d.routing v0)) * (d.routing v1)) * ((d.serviceSCV d.upstream) - 1)))))) ∧
    ((d.positiveDefinite d.cov) ∧ (d.brownian d.cov d.noise))
  feasible := fun d x =>
    (d.measurablePolicy x.action) ∧
    (∀ v0 : ((Fin p.nBuffer) → ℝ), ((∀ v1 : (Fin p.nBuffer), ((v0 v1) ≥ 0)) → (∀ v1 : (Fin p.nBuffer), (((((d.beta v1) - ((d.routing v1) * (d.beta d.upstream))) - (d.eta v1)) ≤ (x.action v0 v1)) ∧ ((x.action v0 v1) ≤ ((d.beta v1) - ((d.routing v1) * (d.beta d.upstream)))))))) ∧
    ((d.nonanticipating (d.stateOf x.action)) ∧ (d.nonanticipating (d.pushOf x.action))) ∧
    (d.almostSure (fun v0 : p.World => (∀ v1 : (Fin p.nBuffer), (((d.stateOf x.action v0 0 v1) = (d.initial v1)) ∧ ((d.pushOf x.action v0 0 v1) = 0) ∧ (d.continuousPath (fun v2 : ℝ => (d.pushOf x.action v0 v2 v1))) ∧ (∀ v2 : ℝ, ((v2 ≥ 0) → (∀ v3 : ℝ, ((v3 ≥ v2) → ((d.pushOf x.action v0 v2 v1) ≤ (d.pushOf x.action v0 v3 v1)))))) ∧ ((d.incrementMass (fun v2 : ℝ => (d.pushOf x.action v0 v2 v1)) (fun v2 : ℝ => ((v2 ≥ 0) ∧ ((d.stateOf x.action v0 v2 v1) > 0)))) = 0))))) ∧
    (d.almostSure (fun v0 : p.World => (∀ v1 : ℝ, ((v1 ≥ 0) → (∀ v2 : (Fin p.nBuffer), (((d.stateOf x.action v0 v1 v2) ≥ 0) ∧ ((d.stateOf x.action v0 v1 v2) = (((((d.initial v2) + (d.noise v0 v1 v2)) - (d.integral v1 (fun v3 : ℝ => (x.action (d.stateOf x.action v0 v3) v2)))) + (d.pushOf x.action v0 v1 v2)) - ((d.routing v2) * (d.pushOf x.action v0 v1 d.upstream))))))))))
  observe := fun _ x => x
  value := fun d x =>
    (d.expectation (fun v0 : p.World => (d.halfLineIntegral (fun v1 : ℝ => ((Real.exp ((-d.discountRate) * v1)) * (∑ v2 : (Fin p.nBuffer), (((d.hold v2) * (d.stateOf x.action v0 v1 v2)) + ((d.ctrlCost v2) * (x.action (d.stateOf x.action v0 v1) v2)))))))))
  sense := .min

end
end WholeReference
