import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

-- Generated from this problem's ModelSpec.json, grounded in mathematical_model.tex.
namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
set_option linter.unusedVariables false

structure Parameter where
  facility : Nat
  customer : Nat
  route : Nat

structure Input (p : Parameter) where
  eligible : Fin p.facility → Fin p.customer → Bool
  visits : Fin p.route → Fin p.customer → Bool
  starts : Fin p.route → Fin p.facility → Bool
  linked : Fin p.facility → Fin p.customer → Fin p.route → Bool
  demand : Fin p.customer → ℝ
  routeLoad : Fin p.route → ℝ
  capacity : Fin p.facility → ℝ
  fixed : Fin p.facility → ℝ
  routeCost : Fin p.route → ℝ
  directCost : Fin p.facility → Fin p.customer → ℝ
  vehicleCap : ℝ
  facilityWeight : ℝ
  routeWeight : ℝ
  assignWeight : ℝ

structure Plan (p : Parameter) where
  opened : Fin p.facility → ℝ
  selected : Fin p.route → ℝ
  allocation : Fin p.facility → Fin p.customer → ℝ
  fleet : Fin p.facility → ℝ

abbrev Value (_ : Parameter) := ℝ

-- 单车载重上限严格为正
noncomputable def positiveLoad (p : Parameter) (d : Input p) : Prop :=
  by classical exact ((d.vehicleCap) > (0 : ℝ))

-- 每个客户恰好被直接分配或路径服务一次
noncomputable def serveOnce (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.customer, (((∑ idx1 : Fin p.facility, (if ((d.eligible idx1 idx0) = true) then (x.allocation idx1 idx0) else (0 : ℝ))) + (∑ idx1 : Fin p.route, (if ((d.visits idx1 idx0) = true) then (x.selected idx1) else (0 : ℝ)))) = (1 : ℝ)))

-- 设施直接服务与路径服务总载荷不超过开放容量
noncomputable def facilityLimit (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.facility, (((∑ idx1 : Fin p.customer, (if ((d.eligible idx0 idx1) = true) then ((d.demand idx1) * (x.allocation idx0 idx1)) else (0 : ℝ))) + (∑ idx1 : Fin p.route, (if ((d.starts idx1 idx0) = true) then ((d.routeLoad idx1) * (x.selected idx1)) else (0 : ℝ)))) ≤ ((d.capacity idx0) * (x.opened idx0))))

-- 直接分配只能使用已开放设施
noncomputable def allocationLink (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.facility, (∀ idx1 : Fin p.customer, (((d.eligible idx0 idx1) = true) → ((x.allocation idx0 idx1) ≤ (x.opened idx0)))))

-- 设施客户对的关联路径数不超过设施开放数量
noncomputable def routeLink (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.facility, (∀ idx1 : Fin p.customer, ((∑ idx2 : Fin p.route, (if ((d.linked idx0 idx1 idx2) = true) then (x.selected idx2) else (0 : ℝ))) ≤ (x.opened idx0))))

-- 每个设施发出的路径数等于车辆数
noncomputable def countFleet (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.facility, ((∑ idx1 : Fin p.route, (if ((d.starts idx1 idx0) = true) then (x.selected idx1) else (0 : ℝ))) = (x.fleet idx0)))

-- 总车数满足范围外需求导出的向上取整下界
noncomputable def minimumFleet (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (((∑ idx0 : Fin p.facility, (x.fleet idx0)) * (d.vehicleCap)) ≥ (∑ idx0 : Fin p.customer, (if (∀ idx1 : Fin p.facility, ((d.eligible idx1 idx0) = false)) then (d.demand idx0) else (0 : ℝ))))

-- 设施路径分配车辆均取非负整数并将不存在的分配坐标置零
noncomputable def domains (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact ((∀ idx0 : Fin p.facility, (∃ n : Nat, (x.opened idx0) = (n : ℝ))) ∧ (∀ idx0 : Fin p.route, (∃ n : Nat, (x.selected idx0) = (n : ℝ))) ∧ (∀ idx0 : Fin p.facility, (∀ idx1 : Fin p.customer, (∃ n : Nat, (x.allocation idx0 idx1) = (n : ℝ)))) ∧ (∀ idx0 : Fin p.facility, (∃ n : Nat, (x.fleet idx0) = (n : ℝ))) ∧ (∀ idx0 : Fin p.facility, (∀ idx1 : Fin p.customer, (((d.eligible idx0 idx1) = false) → ((x.allocation idx0 idx1) = (0 : ℝ))))))

-- 加权设施费用路径费用和直接分配费用之和
noncomputable def totalCost (p : Parameter) (d : Input p) (x : Plan p) : ℝ :=
  by classical exact ((((d.facilityWeight) * (∑ idx0 : Fin p.facility, ((d.fixed idx0) * (x.opened idx0)))) + ((d.routeWeight) * (∑ idx0 : Fin p.route, ((d.routeCost idx0) * (x.selected idx0))))) + ((d.assignWeight) * (∑ idx0 : Fin p.customer, (∑ idx1 : Fin p.facility, (if ((d.eligible idx1 idx0) = true) then ((d.directCost idx1 idx0) * (x.allocation idx1 idx0)) else (0 : ℝ))))))

noncomputable def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => positiveLoad p d
  feasible := fun d x => serveOnce p d x ∧ facilityLimit p d x ∧ allocationLink p d x ∧ routeLink p d x ∧ countFleet p d x ∧ minimumFleet p d x ∧ domains p d x
  observe := fun _ x => x
  value := fun d x => totalCost p d x
  sense := .min

end WholeReference
