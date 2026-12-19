import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

-- Generated from this problem's ModelSpec.json, grounded in mathematical_model.tex.
namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
set_option linter.unusedVariables false

structure Parameter where
  vehicle : Nat
  arc : Nat
  node : Nat
  request : Nat
  conflict : Nat
  cover : Nat

structure Input (p : Parameter) where
  sourceNode : Fin p.node → Bool
  sinkNode : Fin p.node → Bool
  tail : Fin p.arc → Fin p.node → Bool
  head : Fin p.arc → Fin p.node → Bool
  pickup : Fin p.request → Fin p.arc → Bool
  dropoff : Fin p.request → Fin p.arc → Bool
  conflicts : Fin p.conflict → Fin p.arc → Bool
  required : Fin p.cover → Fin p.arc → Bool
  cost : Fin p.arc → ℝ
  energy : Fin p.arc → ℝ
  capacity : ℝ

structure Plan (p : Parameter) where
  used : Fin p.vehicle → Fin p.arc → ℝ

abbrev Value (_ : Parameter) := ℝ

-- 网络恰有一个起点和一个不同的终点
noncomputable def terminalData (p : Parameter) (d : Input p) : Prop :=
  by classical exact (((∑ idx0 : Fin p.node, (if ((d.sourceNode idx0) = true) then (1 : ℝ) else (0 : ℝ))) = (1 : ℝ)) ∧ ((∑ idx0 : Fin p.node, (if ((d.sinkNode idx0) = true) then (1 : ℝ) else (0 : ℝ))) = (1 : ℝ)) ∧ (∀ idx0 : Fin p.node, (((d.sourceNode idx0) = true) → ((d.sinkNode idx0) = false))))

-- 每条有向弧各有一个起点和一个终点
noncomputable def endpointData (p : Parameter) (d : Input p) : Prop :=
  by classical exact (∀ idx0 : Fin p.arc, (((∑ idx1 : Fin p.node, (if ((d.tail idx0 idx1) = true) then (1 : ℝ) else (0 : ℝ))) = (1 : ℝ)) ∧ ((∑ idx1 : Fin p.node, (if ((d.head idx0 idx1) = true) then (1 : ℝ) else (0 : ℝ))) = (1 : ℝ))))

-- 同一起点和终点仅标识一条时空弧
noncomputable def distinctArcs (p : Parameter) (d : Input p) : Prop :=
  by classical exact (∀ idx0 : Fin p.arc, (∀ idx1 : Fin p.arc, ((∀ idx2 : Fin p.node, (((d.tail idx0 idx2) = (d.tail idx1 idx2)) ∧ ((d.head idx0 idx2) = (d.head idx1 idx2)))) → (idx0 = idx1))))

-- 每辆车从网络起点出发一次
noncomputable def startFlow (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.vehicle, (∀ idx1 : Fin p.node, (((d.sourceNode idx1) = true) → ((∑ idx2 : Fin p.arc, (if ((d.tail idx2 idx1) = true) then (x.used idx0 idx2) else (0 : ℝ))) = (1 : ℝ)))))

-- 每辆车到达网络终点一次
noncomputable def endFlow (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.vehicle, (∀ idx1 : Fin p.node, (((d.sinkNode idx1) = true) → ((∑ idx2 : Fin p.arc, (if ((d.head idx2 idx1) = true) then (x.used idx0 idx2) else (0 : ℝ))) = (1 : ℝ)))))

-- 每辆车在中间节点流量守恒
noncomputable def internalFlow (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.vehicle, (∀ idx1 : Fin p.node, ((((d.sourceNode idx1) = false) ∧ ((d.sinkNode idx1) = false)) → ((∑ idx2 : Fin p.arc, (if ((d.tail idx2 idx1) = true) then (x.used idx0 idx2) else (0 : ℝ))) = (∑ idx2 : Fin p.arc, (if ((d.head idx2 idx1) = true) then (x.used idx0 idx2) else (0 : ℝ)))))))

-- 同车同一请求上下车次数相等
noncomputable def pairedTrips (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.vehicle, (∀ idx1 : Fin p.request, ((∑ idx2 : Fin p.arc, (if ((d.pickup idx1 idx2) = true) then (x.used idx0 idx2) else (0 : ℝ))) = (∑ idx2 : Fin p.arc, (if ((d.dropoff idx1 idx2) = true) then (x.used idx0 idx2) else (0 : ℝ))))))

-- 每辆车总耗电量不超过电量上限
noncomputable def energyBudget (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.vehicle, ((∑ idx1 : Fin p.arc, ((d.energy idx1) * (x.used idx0 idx1))) ≤ (d.capacity)))

-- 每个互斥弧组至多使用一次
noncomputable def mutualExclusion (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.conflict, ((∑ idx1 : Fin p.vehicle, (∑ idx2 : Fin p.arc, (if ((d.conflicts idx0 idx2) = true) then (x.used idx1 idx2) else (0 : ℝ)))) ≤ (1 : ℝ)))

-- 每个必须覆盖弧组至少使用一次
noncomputable def coverTrips (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.cover, ((∑ idx1 : Fin p.vehicle, (∑ idx2 : Fin p.arc, (if ((d.required idx0 idx2) = true) then (x.used idx1 idx2) else (0 : ℝ)))) ≥ (1 : ℝ)))

-- 车辆行驶时空弧为二元决策
noncomputable def binaryUse (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.vehicle, (∀ idx1 : Fin p.arc, ((x.used idx0 idx1) = 0 ∨ (x.used idx0 idx1) = 1)))

-- 最大化车辆总运行费用的相反数
noncomputable def negativeCost (p : Parameter) (d : Input p) (x : Plan p) : ℝ :=
  by classical exact (∑ idx0 : Fin p.vehicle, (∑ idx1 : Fin p.arc, (((0 : ℝ) - (d.cost idx1)) * (x.used idx0 idx1))))

noncomputable def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => terminalData p d ∧ endpointData p d ∧ distinctArcs p d
  feasible := fun d x => startFlow p d x ∧ endFlow p d x ∧ internalFlow p d x ∧ pairedTrips p d x ∧ energyBudget p d x ∧ mutualExclusion p d x ∧ coverTrips p d x ∧ binaryUse p d x
  observe := fun _ x => x
  value := fun d x => negativeCost p d x
  sense := .max

end WholeReference
