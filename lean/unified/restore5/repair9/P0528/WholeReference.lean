import ModelJudge
import Mathlib.Data.Real.EReal
import Mathlib.Data.Real.Basic

namespace WholeReference
set_option autoImplicit false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable

-- P0528 · 固定车辆容量，保留扩展值并区分未定义费用。积分、连续性与可积性按给定矩形解释，面积项先积 y 再积 x，需求沿路线由 y 累积至末端。空载运力也保留车辆时间及里程成本。单坐标最优条件不作为约束。
abbrev Parameter := Unit

structure Input (p : Parameter) where
  lengthRoad : ℝ
  widthRoad : ℝ
  capacity : ℝ
  trunk : ℝ
  minHead : ℝ
  maxHead : ℝ
  walkSpeed : ℝ
  busSpeed : ℝ
  fixedLoss : ℝ
  alight : ℝ
  board : ℝ
  toTrunk : ℝ
  toFeeder : ℝ
  timeValue : ℝ
  stopRate : ℝ
  distanceRate : ℝ
  fleetRate : ℝ
  pickup : (ℝ → (ℝ → ℝ))
  dropoff : (ℝ → (ℝ → ℝ))
  continuousArea : (ℝ → (ℝ → ((ℝ → (ℝ → ℝ)) → Prop)))
  integral : (ℝ → (ℝ → ((ℝ → ℝ) → ℝ)))
  areaIntegral : (ℝ → (ℝ → ((ℝ → (ℝ → ℝ)) → ℝ)))
  finiteLine : (ℝ → ((ℝ → ℝ) → Prop))
  finiteArea : (ℝ → (ℝ → ((ℝ → (ℝ → ℝ)) → Prop)))

structure Plan (p : Parameter) where
  spacing : (ℝ → ℝ)
  headP : (ℝ → ℝ)
  headD : (ℝ → ℝ)
  stopGap : (ℝ → (ℝ → ℝ))

abbrev Value (_ : Parameter) := ENNReal

-- Keep the existing finite-integral predicates. For nonnegative measurable
-- integrands, failure of finiteness means divergence to positive infinity.
-- Only defined costs get a witness in the graph. The finite branch is unchanged.
def classify (finite definedCost : Prop) (finiteValue : ℝ) : Option ENNReal :=
  if finite then some (ENNReal.ofReal finiteValue)
  else if definedCost then some ⊤ else none

def finiteCost {p : Parameter} (d : Input p) (x : Plan p) : ℝ :=
    ((((((((((d.stopRate / d.timeValue) * (d.areaIntegral d.lengthRoad d.widthRoad (fun v0 : ℝ => (fun v1 : ℝ => (1 / ((x.spacing v0) * (x.stopGap v0 v1))))))) + ((d.distanceRate / d.timeValue) * (d.integral 0 d.lengthRoad (fun v0 : ℝ => (((d.widthRoad + v0) / (x.spacing v0)) * ((1 / (x.headP v0)) + (1 / (x.headD v0)))))))) + ((d.fleetRate / d.timeValue) * (((d.integral 0 d.lengthRoad (fun v0 : ℝ => (((d.widthRoad + v0) / ((x.spacing v0) * d.busSpeed)) * ((1 / (x.headP v0)) + (1 / (x.headD v0)))))) + (d.areaIntegral d.lengthRoad d.widthRoad (fun v0 : ℝ => (fun v1 : ℝ => ((d.fixedLoss / ((x.spacing v0) * (x.stopGap v0 v1))) * ((1 / (x.headP v0)) + (1 / (x.headD v0)))))))) + (d.areaIntegral d.lengthRoad d.widthRoad (fun v0 : ℝ => (fun v1 : ℝ => ((d.alight + d.board) * ((d.pickup v0 v1) + (d.dropoff v0 v1))))))))) + (d.areaIntegral d.lengthRoad d.widthRoad (fun v0 : ℝ => (fun v1 : ℝ => ((((x.spacing v0) + (x.stopGap v0 v1)) / (4 * d.walkSpeed)) * ((d.pickup v0 v1) + (d.dropoff v0 v1))))))) + (d.areaIntegral d.lengthRoad d.widthRoad (fun v0 : ℝ => (fun v1 : ℝ => ((((((x.headP v0) / 2) + ((((d.alight / 2) * (x.spacing v0)) * (x.headP v0)) * (d.integral 0 d.widthRoad (fun v2 : ℝ => (d.pickup v0 v2))))) + d.toTrunk) + (d.trunk / 2)) * (d.pickup v0 v1)))))) + (d.areaIntegral d.lengthRoad d.widthRoad (fun v0 : ℝ => (fun v1 : ℝ => (((d.toFeeder + ((x.headD v0) / 2)) + ((((d.board / 2) * (x.spacing v0)) * d.trunk) * (d.integral 0 d.widthRoad (fun v2 : ℝ => (d.dropoff v0 v2))))) * (d.dropoff v0 v1)))))) + (d.areaIntegral d.lengthRoad d.widthRoad (fun v0 : ℝ => (fun v1 : ℝ => (((v0 + v1) / d.busSpeed) * ((d.pickup v0 v1) + (d.dropoff v0 v1))))))) + (d.fixedLoss * (d.areaIntegral d.lengthRoad d.widthRoad (fun v0 : ℝ => (fun v1 : ℝ => (((d.integral v1 d.widthRoad (fun v2 : ℝ => (d.pickup v0 v2))) + (d.integral v1 d.widthRoad (fun v2 : ℝ => (d.dropoff v0 v2)))) / (x.stopGap v0 v1))))))) + (d.areaIntegral d.lengthRoad d.widthRoad (fun v0 : ℝ => (fun v1 : ℝ => (((((d.board * (x.spacing v0)) * (x.headP v0)) * (d.pickup v0 v1)) * (d.integral v1 d.widthRoad (fun v2 : ℝ => (d.pickup v0 v2)))) + ((((d.alight * (x.spacing v0)) * (x.headD v0)) * (d.dropoff v0 v1)) * (d.integral v1 d.widthRoad (fun v2 : ℝ => (d.dropoff v0 v2)))))))))

def allFinite {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
    (d.finiteArea d.lengthRoad d.widthRoad (fun v0 : ℝ => (fun v1 : ℝ => (1 / ((x.spacing v0) * (x.stopGap v0 v1)))))) ∧
    (d.finiteArea d.lengthRoad d.widthRoad (fun v0 : ℝ => (fun v1 : ℝ => ((d.fixedLoss / ((x.spacing v0) * (x.stopGap v0 v1))) * ((1 / (x.headP v0)) + (1 / (x.headD v0))))))) ∧
    (d.finiteArea d.lengthRoad d.widthRoad (fun v0 : ℝ => (fun v1 : ℝ => ((d.alight + d.board) * ((d.pickup v0 v1) + (d.dropoff v0 v1)))))) ∧
    (d.finiteArea d.lengthRoad d.widthRoad (fun v0 : ℝ => (fun v1 : ℝ => ((((x.spacing v0) + (x.stopGap v0 v1)) / (4 * d.walkSpeed)) * ((d.pickup v0 v1) + (d.dropoff v0 v1)))))) ∧
    (d.finiteArea d.lengthRoad d.widthRoad (fun v0 : ℝ => (fun v1 : ℝ => ((((((x.headP v0) / 2) + ((((d.alight / 2) * (x.spacing v0)) * (x.headP v0)) * (d.integral 0 d.widthRoad (fun v2 : ℝ => (d.pickup v0 v2))))) + d.toTrunk) + (d.trunk / 2)) * (d.pickup v0 v1))))) ∧
    (d.finiteArea d.lengthRoad d.widthRoad (fun v0 : ℝ => (fun v1 : ℝ => (((d.toFeeder + ((x.headD v0) / 2)) + ((((d.board / 2) * (x.spacing v0)) * d.trunk) * (d.integral 0 d.widthRoad (fun v2 : ℝ => (d.dropoff v0 v2))))) * (d.dropoff v0 v1))))) ∧
    (d.finiteArea d.lengthRoad d.widthRoad (fun v0 : ℝ => (fun v1 : ℝ => (((v0 + v1) / d.busSpeed) * ((d.pickup v0 v1) + (d.dropoff v0 v1)))))) ∧
    (d.finiteArea d.lengthRoad d.widthRoad (fun v0 : ℝ => (fun v1 : ℝ => (((d.integral v1 d.widthRoad (fun v2 : ℝ => (d.pickup v0 v2))) + (d.integral v1 d.widthRoad (fun v2 : ℝ => (d.dropoff v0 v2)))) / (x.stopGap v0 v1))))) ∧
    (d.finiteArea d.lengthRoad d.widthRoad (fun v0 : ℝ => (fun v1 : ℝ => (((((d.board * (x.spacing v0)) * (x.headP v0)) * (d.pickup v0 v1)) * (d.integral v1 d.widthRoad (fun v2 : ℝ => (d.pickup v0 v2)))) + ((((d.alight * (x.spacing v0)) * (x.headD v0)) * (d.dropoff v0 v1)) * (d.integral v1 d.widthRoad (fun v2 : ℝ => (d.dropoff v0 v2)))))))) ∧
    (d.finiteLine d.lengthRoad (fun v0 : ℝ => (((d.widthRoad + v0) / (x.spacing v0)) * ((1 / (x.headP v0)) + (1 / (x.headD v0)))))) ∧
    (d.finiteLine d.lengthRoad (fun v0 : ℝ => (((d.widthRoad + v0) / ((x.spacing v0) * d.busSpeed)) * ((1 / (x.headP v0)) + (1 / (x.headD v0))))))

-- Only the four products with possibly zero external multipliers can
-- create 0 times infinity. The three fleet integrals are added first.
def definedProducts {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (d.stopRate ≠ 0 ∨
    (d.finiteArea d.lengthRoad d.widthRoad (fun v0 : ℝ => (fun v1 : ℝ => (1 / ((x.spacing v0) * (x.stopGap v0 v1))))))) ∧
  (d.distanceRate ≠ 0 ∨
    (d.finiteLine d.lengthRoad (fun v0 : ℝ => (((d.widthRoad + v0) / (x.spacing v0)) * ((1 / (x.headP v0)) + (1 / (x.headD v0))))))) ∧
  (d.fleetRate ≠ 0 ∨ (
    (d.finiteLine d.lengthRoad (fun v0 : ℝ => (((d.widthRoad + v0) / ((x.spacing v0) * d.busSpeed)) * ((1 / (x.headP v0)) + (1 / (x.headD v0)))))) ∧
    (d.finiteArea d.lengthRoad d.widthRoad (fun v0 : ℝ => (fun v1 : ℝ => ((d.fixedLoss / ((x.spacing v0) * (x.stopGap v0 v1))) * ((1 / (x.headP v0)) + (1 / (x.headD v0))))))) ∧
    (d.finiteArea d.lengthRoad d.widthRoad (fun v0 : ℝ => (fun v1 : ℝ => ((d.alight + d.board) * ((d.pickup v0 v1) + (d.dropoff v0 v1)))))))) ∧
  (d.fixedLoss ≠ 0 ∨
    (d.finiteArea d.lengthRoad d.widthRoad (fun v0 : ℝ => (fun v1 : ℝ => (((d.integral v1 d.widthRoad (fun v2 : ℝ => (d.pickup v0 v2))) + (d.integral v1 d.widthRoad (fun v2 : ℝ => (d.dropoff v0 v2)))) / (x.stopGap v0 v1))))))

def evaluateCost {p : Parameter} (d : Input p) (x : Plan p) : Option ENNReal :=
  classify (allFinite d x) (definedProducts d x) (finiteCost d x)

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p × ENNReal
  accepts := fun d =>
    ((d.lengthRoad > 0) ∧ (d.widthRoad > 0) ∧ (d.capacity ≥ 0) ∧ (d.trunk > 0) ∧ (d.walkSpeed > 0) ∧ (d.busSpeed > 0) ∧ (d.timeValue > 0) ∧ (d.fixedLoss ≥ 0) ∧ (d.alight ≥ 0) ∧ (d.board ≥ 0) ∧ (d.toTrunk ≥ 0) ∧ (d.toFeeder ≥ 0) ∧ (d.stopRate ≥ 0) ∧ (d.distanceRate ≥ 0) ∧ (d.fleetRate ≥ 0)) ∧
    ((d.continuousArea d.lengthRoad d.widthRoad d.pickup) ∧ (d.continuousArea d.lengthRoad d.widthRoad d.dropoff)) ∧
    (∀ v0 : ℝ, (∀ v1 : ℝ, ((((0 ≤ v0) ∧ (v0 ≤ d.lengthRoad)) ∧ ((0 ≤ v1) ∧ (v1 ≤ d.widthRoad))) → (((d.pickup v0 v1) ≥ 0) ∧ ((d.dropoff v0 v1) ≥ 0)))))
  feasible := fun d raw =>
    let x := raw.1
    ((d.finiteLine d.lengthRoad x.spacing) ∧ (d.finiteLine d.lengthRoad x.headP) ∧ (d.finiteLine d.lengthRoad x.headD) ∧ (d.finiteArea d.lengthRoad d.widthRoad x.stopGap)) ∧
    (∀ v0 : ℝ, (((0 ≤ v0) ∧ (v0 ≤ d.lengthRoad)) → (((x.spacing v0) > 0) ∧ ((x.headP v0) > 0) ∧ ((x.headD v0) > 0) ∧ (∀ v1 : ℝ, (((0 ≤ v1) ∧ (v1 ≤ d.widthRoad)) → ((x.stopGap v0 v1) > 0)))))) ∧
    (∀ v0 : ℝ, (((0 ≤ v0) ∧ (v0 ≤ d.lengthRoad)) → (((((d.integral 0 d.widthRoad (fun v1 : ℝ => (d.pickup v0 v1))) * (x.spacing v0)) * (x.headP v0)) ≤ d.capacity) ∧ ((((d.integral 0 d.widthRoad (fun v1 : ℝ => (d.dropoff v0 v1))) * (x.spacing v0)) * (x.headD v0)) ≤ d.capacity)))) ∧
    (∀ v0 : ℝ, (((0 ≤ v0) ∧ (v0 ≤ d.lengthRoad)) → ((d.minHead ≤ (x.headP v0)) ∧ ((x.headP v0) ≤ d.maxHead) ∧ ((max d.minHead d.trunk) ≤ (x.headD v0)) ∧ ((x.headD v0) ≤ d.maxHead)))) ∧
    evaluateCost d x = some raw.2
  observe := fun _ raw => raw.1
  value := fun _ raw => raw.2
  sense := .min

end
end WholeReference
