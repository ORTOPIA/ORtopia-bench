import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

-- Generated from this problem's ModelSpec.json, grounded in mathematical_model.tex.
namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
set_option linter.unusedVariables false

structure Parameter where
  node : Nat
  vehicle : Nat
  period : Nat

structure Input (p : Parameter) where
  role : Fin p.node → ℝ
  travel : Fin p.node → Fin p.node → ℝ
  energy : Fin p.node → Fin p.node → ℝ
  svc : Fin p.node → ℝ
  qty : Fin p.node → ℝ
  early : Fin p.node → ℝ
  late : Fin p.node → ℝ
  cargoCap : ℝ
  batt : ℝ
  physical : ℝ
  delta : ℝ
  priceBuy : Fin p.period → ℝ
  priceSell : Fin p.period → ℝ
  night : ℝ

structure Plan (p : Parameter) where
  arc : Fin p.node → Fin p.node → Fin p.vehicle → ℝ
  charge : Fin p.node → Fin p.period → Fin p.vehicle → ℝ
  sell : Fin p.node → Fin p.period → Fin p.vehicle → ℝ
  arrival : Fin p.node → Fin p.vehicle → ℝ
  soc : Fin p.node → Fin p.vehicle → ℝ
  cargo : Fin p.node → Fin p.vehicle → ℝ

abbrev Value (_ : Parameter) := ℝ

-- 每个节点恰属一种规定类型
noncomputable def nodeRoles (p : Parameter) (d : Input p) : Prop :=
  by classical exact (∀ idx0 : Fin p.node, (((d.role idx0) = (0 : ℝ)) ∨ ((d.role idx0) = (1 : ℝ)) ∨ ((d.role idx0) = ((2 : ℝ) / 1)) ∨ ((d.role idx0) = ((3 : ℝ) / 1))))

-- 出发仓和返回仓各有一个
noncomputable def depots (p : Parameter) (d : Input p) : Prop :=
  by classical exact (((∑ idx0 : Fin p.node, (if ((d.role idx0) = (0 : ℝ)) then (1 : ℝ) else (0 : ℝ))) = (1 : ℝ)) ∧ ((∑ idx0 : Fin p.node, (if ((d.role idx0) = (1 : ℝ)) then (1 : ℝ) else (0 : ℝ))) = (1 : ℝ)))

-- 时间步长和电池容量为正，车辆载货量非负
noncomputable def units (p : Parameter) (d : Input p) : Prop :=
  by classical exact (((0 : ℝ) < (d.delta)) ∧ ((0 : ℝ) < (d.batt)) ∧ ((0 : ℝ) < (d.physical)) ∧ ((0 : ℝ) ≤ (d.cargoCap)))

-- 路上耗时、耗电、服务用时和交货量为非负，时间窗有序
noncomputable def data (p : Parameter) (d : Input p) : Prop :=
  by classical exact ((∀ idx0 : Fin p.node, (∀ idx1 : Fin p.node, (((0 : ℝ) ≤ (d.travel idx0 idx1)) ∧ ((0 : ℝ) ≤ (d.energy idx0 idx1))))) ∧ (∀ idx0 : Fin p.node, (((0 : ℝ) ≤ (d.svc idx0)) ∧ ((0 : ℝ) ≤ (d.qty idx0)) ∧ ((d.early idx0) ≤ (d.late idx0)))))

-- 有效有向弧取二元值，其余坐标补零
noncomputable def binaryArcs (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.node, (∀ idx1 : Fin p.node, (∀ idx2 : Fin p.vehicle, ((((¬ ((d.role idx0) = (1 : ℝ))) ∧ (¬ ((d.role idx1) = (0 : ℝ)))) → ((x.arc idx0 idx1 idx2) = 0 ∨ (x.arc idx0 idx1 idx2) = 1)) ∧ ((¬ ((¬ ((d.role idx0) = (1 : ℝ))) ∧ (¬ ((d.role idx1) = (0 : ℝ))))) → ((x.arc idx0 idx1 idx2) = (0 : ℝ)))))))

-- 可充放电节点的两项决策取二元值，客户坐标补零
noncomputable def binaryCharging (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.node, (∀ idx1 : Fin p.period, (∀ idx2 : Fin p.vehicle, (((¬ ((d.role idx0) = ((2 : ℝ) / 1))) → (((x.charge idx0 idx1 idx2) = 0 ∨ (x.charge idx0 idx1 idx2) = 1) ∧ ((x.sell idx0 idx1 idx2) = 0 ∨ (x.sell idx0 idx1 idx2) = 1))) ∧ (((d.role idx0) = ((2 : ℝ) / 1)) → (((x.charge idx0 idx1 idx2) = (0 : ℝ)) ∧ ((x.sell idx0 idx1 idx2) = (0 : ℝ))))))))

-- 到达时刻非负，节点到达电量和载重均在容量内
noncomputable def domains (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.node, (∀ idx1 : Fin p.vehicle, (((0 : ℝ) ≤ (x.arrival idx0 idx1)) ∧ ((0 : ℝ) ≤ (x.soc idx0 idx1)) ∧ ((x.soc idx0 idx1) ≤ (d.batt)) ∧ ((0 : ℝ) ≤ (x.cargo idx0 idx1)) ∧ ((x.cargo idx0 idx1) ≤ (d.cargoCap)))))

-- 每位客户恰好获得一次服务
noncomputable def once (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.node, (((d.role idx0) = ((2 : ℝ) / 1)) → ((∑ idx1 : Fin p.vehicle, (∑ idx2 : Fin p.node, (x.arc idx0 idx2 idx1))) = (1 : ℝ))))

-- 每辆车进入返回仓一次
noncomputable def returnOnce (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.node, (∀ idx1 : Fin p.vehicle, (((d.role idx0) = (1 : ℝ)) → ((∑ idx2 : Fin p.node, (x.arc idx2 idx0 idx1)) = (1 : ℝ)))))

-- 客户和充电站的入度等于出度
noncomputable def balance (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.node, (∀ idx1 : Fin p.vehicle, ((((d.role idx0) = ((2 : ℝ) / 1)) ∨ ((d.role idx0) = ((3 : ℝ) / 1))) → ((∑ idx2 : Fin p.node, (x.arc idx2 idx0 idx1)) = (∑ idx2 : Fin p.node, (x.arc idx0 idx2 idx1))))))

-- 行驶和服务时间制约下一节点到达时间
noncomputable def serviceClock (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.node, (∀ idx1 : Fin p.node, (∀ idx2 : Fin p.vehicle, (((¬ ((d.role idx0) = (1 : ℝ))) ∧ (¬ ((d.role idx1) = (0 : ℝ)))) → ((((x.arrival idx0 idx2) + (((d.travel idx0 idx1) + (d.svc idx0)) * (x.arc idx0 idx1 idx2))) - ((∑ idx3 : Fin p.period, (d.delta)) * ((1 : ℝ) - (x.arc idx0 idx1 idx2)))) ≤ (x.arrival idx1 idx2))))))

-- 选中充放电时段的结束时间制约下一节点到达时间
noncomputable def powerClock (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.node, (∀ idx1 : Fin p.node, (∀ idx2 : Fin p.period, (∀ idx3 : Fin p.vehicle, (((((d.role idx0) = (0 : ℝ)) ∨ ((d.role idx0) = ((3 : ℝ) / 1))) ∧ (¬ ((d.role idx1) = (0 : ℝ)))) → ((((((((idx2.val) : ℝ) + (1 : ℝ)) * (d.delta)) * ((x.charge idx0 idx2 idx3) + (x.sell idx0 idx2 idx3))) + ((d.travel idx0 idx1) * (x.arc idx0 idx1 idx3))) - ((∑ idx4 : Fin p.period, (d.delta)) * ((1 : ℝ) - (x.arc idx0 idx1 idx3)))) ≤ (x.arrival idx1 idx3)))))))

-- 各节点到达时间满足时间窗
noncomputable def windows (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.node, (∀ idx1 : Fin p.vehicle, (((d.early idx0) ≤ (x.arrival idx0 idx1)) ∧ ((x.arrival idx0 idx1) ≤ (d.late idx0)))))

-- 车辆离仓电量和载货量均满
noncomputable def initial (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.node, (∀ idx1 : Fin p.vehicle, (((d.role idx0) = (0 : ℝ)) → (((x.soc idx0 idx1) = (d.batt)) ∧ ((x.cargo idx0 idx1) = (d.cargoCap))))))

-- 原式的到达电量单侧上界
noncomputable def energyUpper (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.node, (∀ idx1 : Fin p.node, (∀ idx2 : Fin p.vehicle, (((¬ ((d.role idx0) = (1 : ℝ))) ∧ (¬ ((d.role idx1) = (0 : ℝ)))) → ((x.soc idx1 idx2) ≤ ((((x.soc idx0 idx2) + ((d.delta) * (∑ idx3 : Fin p.period, ((x.charge idx0 idx3 idx2) - (x.sell idx0 idx3 idx2))))) - ((d.energy idx0 idx1) * (x.arc idx0 idx1 idx2))) + ((d.batt) * ((1 : ℝ) - (x.arc idx0 idx1 idx2)))))))))

-- 各站总充电不超过到达时空余电量
noncomputable def chargeMax (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.node, (∀ idx1 : Fin p.vehicle, ((¬ ((d.role idx0) = ((2 : ℝ) / 1))) → (((d.delta) * (∑ idx2 : Fin p.period, (x.charge idx0 idx2 idx1))) ≤ ((d.batt) - (x.soc idx0 idx1))))))

-- 各站总放电不超过到达时已有电量
noncomputable def sellMax (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.node, (∀ idx1 : Fin p.vehicle, ((¬ ((d.role idx0) = ((2 : ℝ) / 1))) → (((d.delta) * (∑ idx2 : Fin p.period, (x.sell idx0 idx2 idx1))) ≤ (x.soc idx0 idx1)))))

-- 同车同节点同一时段的充电和放电互斥
noncomputable def exclusive (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.node, (∀ idx1 : Fin p.period, (∀ idx2 : Fin p.vehicle, ((¬ ((d.role idx0) = ((2 : ℝ) / 1))) → (((x.charge idx0 idx1 idx2) + (x.sell idx0 idx1 idx2)) ≤ (1 : ℝ))))))

-- 充电站或返回仓的到达必须早于选中时段开始
noncomputable def beforeCharge (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.node, (∀ idx1 : Fin p.period, (∀ idx2 : Fin p.vehicle, ((((d.role idx0) = ((3 : ℝ) / 1)) ∨ ((d.role idx0) = (1 : ℝ))) → (((x.arrival idx0 idx2) - (((idx1.val) : ℝ) * (d.delta))) ≤ ((∑ idx3 : Fin p.period, (d.delta)) * ((1 : ℝ) - ((x.charge idx0 idx1 idx2) + (x.sell idx0 idx1 idx2)))))))))

-- 原式的到达载货量单侧上界
noncomputable def cargoUpper (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.node, (∀ idx1 : Fin p.node, (∀ idx2 : Fin p.vehicle, (((¬ ((d.role idx0) = (1 : ℝ))) ∧ (¬ ((d.role idx1) = (0 : ℝ)))) → ((x.cargo idx1 idx2) ≤ (((x.cargo idx0 idx2) - ((d.qty idx0) * (x.arc idx0 idx1 idx2))) + ((d.cargoCap) * ((1 : ℝ) - (x.arc idx0 idx1 idx2)))))))))

-- 未访问的充电站到达电量为零
noncomputable def visitedEnergy (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.node, (∀ idx1 : Fin p.vehicle, (((d.role idx0) = ((3 : ℝ) / 1)) → ((x.soc idx0 idx1) ≤ ((d.batt) * (∑ idx2 : Fin p.node, (x.arc idx2 idx0 idx1)))))))

-- 每辆车从出发仓离开一次
noncomputable def departOnce (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.node, (∀ idx1 : Fin p.vehicle, (((d.role idx0) = (0 : ℝ)) → ((∑ idx2 : Fin p.node, (x.arc idx0 idx2 idx1)) = (1 : ℝ)))))

-- 客户和站点上禁止自环
noncomputable def noLoop (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.node, (∀ idx1 : Fin p.vehicle, ((((d.role idx0) = ((2 : ℝ) / 1)) ∨ ((d.role idx0) = ((3 : ℝ) / 1))) → ((x.arc idx0 idx0 idx1) = (0 : ℝ)))))

-- 每辆车在每个充电站最多访问一次
noncomputable def stationOnce (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.node, (∀ idx1 : Fin p.vehicle, (((d.role idx0) = ((3 : ℝ) / 1)) → ((∑ idx2 : Fin p.node, (if ((¬ ((d.role idx2) = (1 : ℝ))) ∧ (¬ (idx2 = idx0))) then (x.arc idx2 idx0 idx1) else (0 : ℝ))) ≤ (1 : ℝ)))))

-- 只有实际访问充电站的车辆可充放电
noncomputable def chargeWhenVisited (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.node, (∀ idx1 : Fin p.period, (∀ idx2 : Fin p.vehicle, (((d.role idx0) = ((3 : ℝ) / 1)) → (((x.charge idx0 idx1 idx2) + (x.sell idx0 idx1 idx2)) ≤ (∑ idx3 : Fin p.node, (if ((¬ ((d.role idx3) = (1 : ℝ))) ∧ (¬ (idx3 = idx0))) then (x.arc idx3 idx0 idx2) else (0 : ℝ))))))))

-- 实际行驶弧严格守恒电量
noncomputable def energyExact (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.node, (∀ idx1 : Fin p.node, (∀ idx2 : Fin p.vehicle, ((((¬ ((d.role idx0) = (1 : ℝ))) ∧ (¬ ((d.role idx1) = (0 : ℝ)))) ∧ ((x.arc idx0 idx1 idx2) = (1 : ℝ))) → ((x.soc idx1 idx2) = (((x.soc idx0 idx2) + ((d.delta) * (∑ idx3 : Fin p.period, ((x.charge idx0 idx3 idx2) - (x.sell idx0 idx3 idx2))))) - (d.energy idx0 idx1)))))))

-- 实际行驶弧严格守恒货量
noncomputable def cargoExact (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.node, (∀ idx1 : Fin p.node, (∀ idx2 : Fin p.vehicle, ((((¬ ((d.role idx0) = (1 : ℝ))) ∧ (¬ ((d.role idx1) = (0 : ℝ)))) ∧ ((x.arc idx0 idx1 idx2) = (1 : ℝ))) → ((x.cargo idx1 idx2) = ((x.cargo idx0 idx2) - (d.qty idx0)))))))

-- 各个时段结束后的电量均在电池容量内
noncomputable def prefixCharge (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.node, (∀ idx1 : Fin p.period, (∀ idx2 : Fin p.vehicle, ((¬ ((d.role idx0) = ((2 : ℝ) / 1))) → (((0 : ℝ) ≤ ((x.soc idx0 idx2) + ((d.delta) * (∑ idx3 : Fin p.period, (if (((idx3.val) : ℝ) ≤ ((idx1.val) : ℝ)) then ((x.charge idx0 idx3 idx2) - (x.sell idx0 idx3 idx2)) else (0 : ℝ)))))) ∧ (((x.soc idx0 idx2) + ((d.delta) * (∑ idx3 : Fin p.period, (if (((idx3.val) : ℝ) ≤ ((idx1.val) : ℝ)) then ((x.charge idx0 idx3 idx2) - (x.sell idx0 idx3 idx2)) else (0 : ℝ))))) ≤ (d.batt)))))))

-- 车辆离仓时间为零
noncomputable def startTime (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.node, (∀ idx1 : Fin p.vehicle, (((d.role idx0) = (0 : ℝ)) → ((x.arrival idx0 idx1) = (0 : ℝ)))))

-- 分时充电支出扣除售电收入，加上返回仓的夜间补电成本
noncomputable def objective (p : Parameter) (d : Input p) (x : Plan p) : ℝ :=
  by classical exact ((∑ idx0 : Fin p.vehicle, (∑ idx1 : Fin p.node, (∑ idx2 : Fin p.period, (if (¬ ((d.role idx1) = ((2 : ℝ) / 1))) then (((d.delta) * ((d.physical) / (d.batt))) * (((x.charge idx1 idx2 idx0) * (d.priceBuy idx2)) - ((x.sell idx1 idx2 idx0) * (d.priceSell idx2)))) else (0 : ℝ))))) + (∑ idx0 : Fin p.vehicle, (∑ idx1 : Fin p.node, (if ((d.role idx1) = (1 : ℝ)) then ((((d.physical) / (d.batt)) * (d.night)) * (((d.batt) - (x.soc idx1 idx0)) - ((d.delta) * (∑ idx2 : Fin p.period, ((x.charge idx1 idx2 idx0) - (x.sell idx1 idx2 idx0)))))) else (0 : ℝ)))))

noncomputable def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => nodeRoles p d ∧ depots p d ∧ units p d ∧ data p d
  feasible := fun d x => binaryArcs p d x ∧ binaryCharging p d x ∧ domains p d x ∧ once p d x ∧ returnOnce p d x ∧ balance p d x ∧ serviceClock p d x ∧ powerClock p d x ∧ windows p d x ∧ initial p d x ∧ energyUpper p d x ∧ chargeMax p d x ∧ sellMax p d x ∧ exclusive p d x ∧ beforeCharge p d x ∧ cargoUpper p d x ∧ visitedEnergy p d x ∧ departOnce p d x ∧ noLoop p d x ∧ stationOnce p d x ∧ chargeWhenVisited p d x ∧ energyExact p d x ∧ cargoExact p d x ∧ prefixCharge p d x ∧ startTime p d x
  observe := fun _ x => x
  value := fun d x => objective p d x
  sense := .min

end WholeReference
