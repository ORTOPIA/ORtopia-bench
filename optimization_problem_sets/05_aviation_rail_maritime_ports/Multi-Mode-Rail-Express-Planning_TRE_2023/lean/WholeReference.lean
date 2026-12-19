import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

-- Generated from this problem's ModelSpec.json, grounded in mathematical_model.tex.
namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
set_option linter.unusedVariables false

structure Parameter where
  od : Nat
  train : Nat
  cargo : Nat
  station : Nat

structure Input (p : Parameter) where
  mode : Fin p.train → ℝ
  belongs : Fin p.od → Fin p.train → Bool
  role : Fin p.station → ℝ
  endpoint : Fin p.od → Fin p.station → Bool
  price : Fin p.cargo → ℝ
  requested : Fin p.od → Fin p.cargo → ℝ
  stationCap : Fin p.station → ℝ
  trainCap : Fin p.train → ℝ
  coachCap : ℝ
  sectionCap : Fin p.station → Fin p.station → ℝ
  handling : Fin p.station → ℝ
  eligible : Fin p.train → Fin p.cargo → Bool
  handlingCost : ℝ
  distanceCost : Fin p.train → ℝ
  coachCost : ℝ
  dedicatedCost : Fin p.train → ℝ
  rejectCost : Fin p.cargo → ℝ
  waitCost : ℝ
  fixedLength : Fin p.train → ℝ
  sectionLength : Fin p.station → Fin p.station → ℝ
  release : Fin p.cargo → ℝ
  fixedStart : Fin p.train → ℝ
  dwell : Fin p.train → Fin p.station → ℝ
  fixedDuration : Fin p.train → ℝ
  handleTime : ℝ
  sectionTime : Fin p.station → Fin p.station → ℝ
  deadline : Fin p.cargo → ℝ
  bigM : ℝ

structure Plan (p : Parameter) where
  quantity : Fin p.od → Fin p.train → Fin p.cargo → ℝ
  coaches : Fin p.train → ℝ
  runs : Fin p.train → ℝ
  assigned : Fin p.od → Fin p.train → Fin p.cargo → ℝ
  visits : Fin p.od → Fin p.train → Fin p.cargo → Fin p.station → ℝ
  arc : Fin p.od → Fin p.train → Fin p.cargo → Fin p.station → Fin p.station → ℝ
  departure : Fin p.train → ℝ
  sequence : Fin p.od → Fin p.train → Fin p.cargo → Fin p.station → ℝ

abbrev Value (_ : Parameter) := ℝ

-- 每列车属于一个起讫点对并具有三类方式中的一种
noncomputable def trainData (p : Parameter) (d : Input p) : Prop :=
  by classical exact (∀ idx0 : Fin p.train, (((∑ idx1 : Fin p.od, (if ((d.belongs idx1 idx0) = true) then (1 : ℝ) else (0 : ℝ))) = (1 : ℝ)) ∧ ((((d.mode idx0) = (1 : ℝ)) ∨ ((d.mode idx0) = ((2 : ℝ) / 1))) ∨ ((d.mode idx0) = ((3 : ℝ) / 1)))))

-- 站点角色明确且每个起讫点对恰有一对不同的端点
noncomputable def stationData (p : Parameter) (d : Input p) : Prop :=
  by classical exact ((∀ idx0 : Fin p.station, ((((d.role idx0) = (0 : ℝ)) ∨ ((d.role idx0) = (1 : ℝ))) ∨ ((d.role idx0) = ((2 : ℝ) / 1)))) ∧ (∀ idx0 : Fin p.od, (((∑ idx1 : Fin p.station, (if (((d.role idx1) = (0 : ℝ)) ∧ ((d.endpoint idx0 idx1) = true)) then (1 : ℝ) else (0 : ℝ))) = (1 : ℝ)) ∧ ((∑ idx1 : Fin p.station, (if (((d.role idx1) = ((2 : ℝ) / 1)) ∧ ((d.endpoint idx0 idx1) = true)) then (1 : ℝ) else (0 : ℝ))) = (1 : ℝ)) ∧ (∀ idx1 : Fin p.station, (((d.role idx1) = (1 : ℝ)) → (¬ ((d.endpoint idx0 idx1) = true)))))))

-- 固定列车的期限资格与给定时刻相符
noncomputable def deadlineData (p : Parameter) (d : Input p) : Prop :=
  by classical exact (∀ idx0 : Fin p.train, (∀ idx1 : Fin p.cargo, ((((d.mode idx0) = (1 : ℝ)) ∨ ((d.mode idx0) = ((2 : ℝ) / 1))) → (((d.eligible idx0 idx1) = true) = (((d.fixedStart idx0) + (d.fixedDuration idx0)) ≤ (d.deadline idx1))))))

-- 承运量不超过该起讫点对和货类的需求
noncomputable def demandLimit (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.od, (∀ idx1 : Fin p.cargo, ((∑ idx2 : Fin p.train, (x.quantity idx0 idx2 idx1)) ≤ (d.requested idx0 idx1))))

-- 货量受运送选择与大常数约束
noncomputable def selectedLoad (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.od, (∀ idx1 : Fin p.train, (∀ idx2 : Fin p.cargo, ((x.quantity idx0 idx1 idx2) ≤ ((d.bigM) * (x.assigned idx0 idx1 idx2))))))

-- 端点车站总处理量不超过能力
noncomputable def stationCapacity (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.station, ((((d.role idx0) = (0 : ℝ)) ∨ ((d.role idx0) = ((2 : ℝ) / 1))) → ((∑ idx1 : Fin p.od, (∑ idx2 : Fin p.train, (∑ idx3 : Fin p.cargo, (if ((d.endpoint idx1 idx0) = true) then (x.quantity idx1 idx2 idx3) else (0 : ℝ))))) ≤ (d.stationCap idx0))))

-- 捎带和专用列车的货量不超过列车容量
noncomputable def trainCapacity (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.od, (∀ idx1 : Fin p.train, ((((d.belongs idx0 idx1) = true) ∧ (((d.mode idx1) = (1 : ℝ)) ∨ ((d.mode idx1) = ((3 : ℝ) / 1)))) → ((∑ idx2 : Fin p.cargo, (x.quantity idx0 idx1 idx2)) ≤ (d.trainCap idx1)))))

-- 固定列车在端点站停靠期间能够完成处理
noncomputable def handlingCapacity (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.od, (∀ idx1 : Fin p.train, (∀ idx2 : Fin p.station, (((((d.belongs idx0 idx1) = true) ∧ (((d.mode idx1) = (1 : ℝ)) ∨ ((d.mode idx1) = ((2 : ℝ) / 1)))) ∧ (((d.role idx2) = (0 : ℝ)) ∨ ((d.role idx2) = ((2 : ℝ) / 1)))) → ((∑ idx3 : Fin p.cargo, (if ((d.endpoint idx0 idx2) = true) then (x.quantity idx0 idx1 idx3) else (0 : ℝ))) ≤ ((d.dwell idx1 idx2) * (d.handling idx2)))))))

-- 固定车次承运时货物已可用
noncomputable def fixedAvailability (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.od, (∀ idx1 : Fin p.train, (∀ idx2 : Fin p.cargo, ((((d.belongs idx0 idx1) = true) ∧ (((d.mode idx1) = (1 : ℝ)) ∨ ((d.mode idx1) = ((2 : ℝ) / 1)))) → (((x.assigned idx0 idx1 idx2) * ((d.release idx2) - (d.fixedStart idx1))) ≤ (0 : ℝ))))))

-- 固定车次的行程及两端处理时间遵守资格标志的截止约束
noncomputable def fixedDeadline (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.od, (∀ idx1 : Fin p.train, (∀ idx2 : Fin p.cargo, ((((d.belongs idx0 idx1) = true) ∧ (((d.mode idx1) = (1 : ℝ)) ∨ ((d.mode idx1) = ((2 : ℝ) / 1)))) → ((if ((d.eligible idx1 idx2) = true) then (((d.fixedStart idx1) + (d.fixedDuration idx1)) + ((((2 : ℝ) / 1) * (d.handleTime)) * (x.quantity idx0 idx1 idx2))) else (0 : ℝ)) ≤ (d.deadline idx2))))))

-- 承运选择不超过预留车厢数
noncomputable def coachLink (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.od, (∀ idx1 : Fin p.train, (∀ idx2 : Fin p.cargo, ((((d.belongs idx0 idx1) = true) ∧ ((d.mode idx1) = ((2 : ℝ) / 1))) → ((x.assigned idx0 idx1 idx2) ≤ (x.coaches idx1))))))

-- 预留车厢不超过三节
noncomputable def coachLimit (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.od, (∀ idx1 : Fin p.train, ((((d.belongs idx0 idx1) = true) ∧ ((d.mode idx1) = ((2 : ℝ) / 1))) → ((x.coaches idx1) ≤ ((3 : ℝ) / 1)))))

-- 预留车厢运量受车厢总容量限制
noncomputable def coachLoad (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.od, (∀ idx1 : Fin p.train, ((((d.belongs idx0 idx1) = true) ∧ ((d.mode idx1) = ((2 : ℝ) / 1))) → ((∑ idx2 : Fin p.cargo, (x.quantity idx0 idx1 idx2)) ≤ ((d.coachCap) * (x.coaches idx1))))))

-- 专用列车仅在开行时承运
noncomputable def dedicatedUse (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.od, (∀ idx1 : Fin p.train, (∀ idx2 : Fin p.cargo, ((((d.belongs idx0 idx1) = true) ∧ ((d.mode idx1) = ((3 : ℝ) / 1))) → ((x.assigned idx0 idx1 idx2) ≤ (x.runs idx1))))))

-- 专用车次承运时货物已可用
noncomputable def dedicatedAvailability (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.od, (∀ idx1 : Fin p.train, (∀ idx2 : Fin p.cargo, ((((d.belongs idx0 idx1) = true) ∧ ((d.mode idx1) = ((3 : ℝ) / 1))) → (((x.assigned idx0 idx1 idx2) * ((d.release idx2) - (x.departure idx1))) ≤ (0 : ℝ))))))

-- 专用列车端点起站至中间站的弧数等于起站标记
noncomputable def originFlow (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.od, (∀ idx1 : Fin p.train, (∀ idx2 : Fin p.cargo, (∀ idx3 : Fin p.station, (((((d.belongs idx0 idx1) = true) ∧ ((d.mode idx1) = ((3 : ℝ) / 1))) ∧ ((d.role idx3) = (0 : ℝ))) → ((∑ idx4 : Fin p.station, (if ((d.role idx4) = (1 : ℝ)) then (x.arc idx0 idx1 idx2 idx3 idx4) else (0 : ℝ))) = (if ((d.endpoint idx0 idx3) = true) then (1 : ℝ) else (0 : ℝ))))))))

-- 中间站到端点终站的弧数等于终站标记
noncomputable def destinationFlow (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.od, (∀ idx1 : Fin p.train, (∀ idx2 : Fin p.cargo, (∀ idx3 : Fin p.station, (((((d.belongs idx0 idx1) = true) ∧ ((d.mode idx1) = ((3 : ℝ) / 1))) ∧ ((d.role idx3) = ((2 : ℝ) / 1))) → ((∑ idx4 : Fin p.station, (if ((d.role idx4) = (1 : ℝ)) then (x.arc idx0 idx1 idx2 idx4 idx3) else (0 : ℝ))) = (if ((d.endpoint idx0 idx3) = true) then (1 : ℝ) else (0 : ℝ))))))))

-- 中间站从起站或中间站的入弧数等于经停选择
noncomputable def incomingVisit (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.od, (∀ idx1 : Fin p.train, (∀ idx2 : Fin p.cargo, (∀ idx3 : Fin p.station, (((((d.belongs idx0 idx1) = true) ∧ ((d.mode idx1) = ((3 : ℝ) / 1))) ∧ ((d.role idx3) = (1 : ℝ))) → ((∑ idx4 : Fin p.station, (if (((d.role idx4) = (1 : ℝ)) ∨ ((d.role idx4) = (0 : ℝ))) then (x.arc idx0 idx1 idx2 idx4 idx3) else (0 : ℝ))) = (x.visits idx0 idx1 idx2 idx3)))))))

-- 中间站到终站或中间站的出弧数等于经停选择
noncomputable def outgoingVisit (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.od, (∀ idx1 : Fin p.train, (∀ idx2 : Fin p.cargo, (∀ idx3 : Fin p.station, (((((d.belongs idx0 idx1) = true) ∧ ((d.mode idx1) = ((3 : ℝ) / 1))) ∧ ((d.role idx3) = (1 : ℝ))) → ((∑ idx4 : Fin p.station, (if (((d.role idx4) = (1 : ℝ)) ∨ ((d.role idx4) = ((2 : ℝ) / 1))) then (x.arc idx0 idx1 idx2 idx3 idx4) else (0 : ℝ))) = (x.visits idx0 idx1 idx2 idx3)))))))

-- 连续中间站的顺序号满足有限大常数约束
noncomputable def stationOrder (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.od, (∀ idx1 : Fin p.train, (∀ idx2 : Fin p.cargo, (∀ idx3 : Fin p.station, (∀ idx4 : Fin p.station, (((((d.belongs idx0 idx1) = true) ∧ ((d.mode idx1) = ((3 : ℝ) / 1))) ∧ ((d.role idx3) = (1 : ℝ)) ∧ ((d.role idx4) = (1 : ℝ))) → ((((x.sequence idx0 idx1 idx2 idx3) - ((d.bigM) * ((1 : ℝ) - (x.arc idx0 idx1 idx2 idx3 idx4)))) + (1 : ℝ)) ≤ (x.sequence idx0 idx1 idx2 idx4))))))))

-- 专用车次发车行驶及处理时间不超过期限
noncomputable def dedicatedDeadline (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.od, (∀ idx1 : Fin p.train, (∀ idx2 : Fin p.cargo, ((((d.belongs idx0 idx1) = true) ∧ ((d.mode idx1) = ((3 : ℝ) / 1))) → ((((x.departure idx1) + (∑ idx3 : Fin p.station, (∑ idx4 : Fin p.station, (if ((((d.role idx3) = (0 : ℝ)) ∨ ((d.role idx3) = (1 : ℝ))) ∧ (((d.role idx4) = (1 : ℝ)) ∨ ((d.role idx4) = ((2 : ℝ) / 1)))) then ((d.sectionTime idx3 idx4) * (x.arc idx0 idx1 idx2 idx3 idx4)) else (0 : ℝ))))) + ((((2 : ℝ) / 1) * (d.handleTime)) * (x.quantity idx0 idx1 idx2))) ≤ (d.deadline idx2))))))

-- 所有专用车次在每对站点的货量不超过区段容量
noncomputable def sectionLoad (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.station, (∀ idx1 : Fin p.station, ((∑ idx2 : Fin p.od, (∑ idx3 : Fin p.train, (∑ idx4 : Fin p.cargo, (if (((d.belongs idx2 idx3) = true) ∧ ((d.mode idx3) = ((3 : ℝ) / 1))) then ((x.quantity idx2 idx3 idx4) * (x.arc idx2 idx3 idx4 idx0 idx1)) else (0 : ℝ))))) ≤ (d.sectionCap idx0 idx1))))

-- 连续承运量非负
noncomputable def quantityDomain (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.od, (∀ idx1 : Fin p.train, (∀ idx2 : Fin p.cargo, ((0 : ℝ) ≤ (x.quantity idx0 idx1 idx2)))))

-- 预留车厢数量为正整数
noncomputable def coachDomain (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.train, (((d.mode idx0) = ((2 : ℝ) / 1)) → ((∃ n : Nat, (x.coaches idx0) = (n : ℝ)) ∧ ((1 : ℝ) ≤ (x.coaches idx0)))))

-- 承运选择为二元
noncomputable def assignmentDomain (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.od, (∀ idx1 : Fin p.train, (∀ idx2 : Fin p.cargo, ((x.assigned idx0 idx1 idx2) = 0 ∨ (x.assigned idx0 idx1 idx2) = 1))))

-- 开行经停与路段选择均为二元
noncomputable def routeDomains (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact ((∀ idx0 : Fin p.train, (((d.mode idx0) = ((3 : ℝ) / 1)) → ((x.runs idx0) = 0 ∨ (x.runs idx0) = 1))) ∧ (∀ idx0 : Fin p.od, (∀ idx1 : Fin p.train, (∀ idx2 : Fin p.cargo, (∀ idx3 : Fin p.station, ((((d.belongs idx0 idx1) = true) ∧ ((d.mode idx1) = ((3 : ℝ) / 1))) → ((x.visits idx0 idx1 idx2 idx3) = 0 ∨ (x.visits idx0 idx1 idx2 idx3) = 1)))))) ∧ (∀ idx0 : Fin p.od, (∀ idx1 : Fin p.train, (∀ idx2 : Fin p.cargo, (∀ idx3 : Fin p.station, (∀ idx4 : Fin p.station, ((((d.belongs idx0 idx1) = true) ∧ ((d.mode idx1) = ((3 : ℝ) / 1))) → ((x.arc idx0 idx1 idx2 idx3 idx4) = 0 ∨ (x.arc idx0 idx1 idx2 idx3 idx4) = 1))))))))

-- 专用车次发车时间非负
noncomputable def departureDomain (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.train, (((d.mode idx0) = ((3 : ℝ) / 1)) → ((0 : ℝ) ≤ (x.departure idx0))))

-- 专用车次的车站顺序号为正整数
noncomputable def orderDomain (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.od, (∀ idx1 : Fin p.train, (∀ idx2 : Fin p.cargo, (∀ idx3 : Fin p.station, ((((d.belongs idx0 idx1) = true) ∧ ((d.mode idx1) = ((3 : ℝ) / 1))) → ((∃ n : Nat, (x.sequence idx0 idx1 idx2 idx3) = (n : ℝ)) ∧ ((1 : ℝ) ≤ (x.sequence idx0 idx1 idx2 idx3))))))))

-- 不属于起讫点对的列车运量与承运选择为零
noncomputable def odEligibility (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.od, (∀ idx1 : Fin p.train, (∀ idx2 : Fin p.cargo, ((¬ ((d.belongs idx0 idx1) = true)) → (((x.quantity idx0 idx1 idx2) = (0 : ℝ)) ∧ ((x.assigned idx0 idx1 idx2) = (0 : ℝ)))))))

-- 未达到期限资格的固定车次运量与承运选择为零
noncomputable def timeEligibility (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.od, (∀ idx1 : Fin p.train, (∀ idx2 : Fin p.cargo, (((((d.belongs idx0 idx1) = true) ∧ (((d.mode idx1) = (1 : ℝ)) ∨ ((d.mode idx1) = ((2 : ℝ) / 1)))) ∧ ((d.eligible idx1 idx2) = false)) → (((x.quantity idx0 idx1 idx2) = (0 : ℝ)) ∧ ((x.assigned idx0 idx1 idx2) = (0 : ℝ)))))))

-- 仅为统一数组补入的域外坐标为零
noncomputable def inactiveCoordinates (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact ((∀ idx0 : Fin p.train, ((¬ ((d.mode idx0) = ((2 : ℝ) / 1))) → ((x.coaches idx0) = (0 : ℝ)))) ∧ (∀ idx0 : Fin p.train, ((¬ ((d.mode idx0) = ((3 : ℝ) / 1))) → (((x.runs idx0) = (0 : ℝ)) ∧ ((x.departure idx0) = (0 : ℝ))))) ∧ (∀ idx0 : Fin p.od, (∀ idx1 : Fin p.train, (∀ idx2 : Fin p.cargo, (∀ idx3 : Fin p.station, ((¬ (((d.belongs idx0 idx1) = true) ∧ ((d.mode idx1) = ((3 : ℝ) / 1)))) → (((x.visits idx0 idx1 idx2 idx3) = (0 : ℝ)) ∧ ((x.sequence idx0 idx1 idx2 idx3) = (0 : ℝ)))))))) ∧ (∀ idx0 : Fin p.od, (∀ idx1 : Fin p.train, (∀ idx2 : Fin p.cargo, (∀ idx3 : Fin p.station, (∀ idx4 : Fin p.station, ((¬ (((d.belongs idx0 idx1) = true) ∧ ((d.mode idx1) = ((3 : ℝ) / 1)))) → ((x.arc idx0 idx1 idx2 idx3 idx4) = (0 : ℝ)))))))))

-- 运输收入减两端处理预留专用运输拒运及等待成本
noncomputable def netProfit (p : Parameter) (d : Input p) (x : Plan p) : ℝ :=
  by classical exact (((((((((∑ idx0 : Fin p.od, (∑ idx1 : Fin p.train, (∑ idx2 : Fin p.cargo, ((d.price idx2) * (x.quantity idx0 idx1 idx2))))) - (∑ idx0 : Fin p.od, (∑ idx1 : Fin p.train, (∑ idx2 : Fin p.cargo, ((((2 : ℝ) / 1) * (d.handlingCost)) * (x.quantity idx0 idx1 idx2)))))) - (∑ idx0 : Fin p.od, (∑ idx1 : Fin p.train, (∑ idx2 : Fin p.cargo, (if (((d.belongs idx0 idx1) = true) ∧ ((d.mode idx1) = ((2 : ℝ) / 1))) then (((d.distanceCost idx1) * (d.fixedLength idx1)) * (x.quantity idx0 idx1 idx2)) else (0 : ℝ)))))) - (∑ idx0 : Fin p.od, (∑ idx1 : Fin p.train, (if (((d.belongs idx0 idx1) = true) ∧ ((d.mode idx1) = ((2 : ℝ) / 1))) then ((d.coachCost) * (x.coaches idx1)) else (0 : ℝ))))) - (∑ idx0 : Fin p.od, (∑ idx1 : Fin p.train, (∑ idx2 : Fin p.cargo, (∑ idx3 : Fin p.station, (∑ idx4 : Fin p.station, (if ((((d.belongs idx0 idx1) = true) ∧ ((d.mode idx1) = ((3 : ℝ) / 1))) ∧ ((((d.role idx3) = (0 : ℝ)) ∨ ((d.role idx3) = (1 : ℝ))) ∧ (((d.role idx4) = (1 : ℝ)) ∨ ((d.role idx4) = ((2 : ℝ) / 1))))) then ((((d.distanceCost idx1) * (d.sectionLength idx3 idx4)) * (x.quantity idx0 idx1 idx2)) * (x.arc idx0 idx1 idx2 idx3 idx4)) else (0 : ℝ)))))))) - (∑ idx0 : Fin p.od, (∑ idx1 : Fin p.train, (if (((d.belongs idx0 idx1) = true) ∧ ((d.mode idx1) = ((3 : ℝ) / 1))) then ((d.dedicatedCost idx1) * (x.runs idx1)) else (0 : ℝ))))) - (∑ idx0 : Fin p.od, (∑ idx1 : Fin p.cargo, ((d.rejectCost idx1) * ((d.requested idx0 idx1) - (∑ idx2 : Fin p.train, (x.quantity idx0 idx2 idx1))))))) - (∑ idx0 : Fin p.od, (∑ idx1 : Fin p.train, (∑ idx2 : Fin p.cargo, (if (((d.belongs idx0 idx1) = true) ∧ (((d.mode idx1) = (1 : ℝ)) ∨ ((d.mode idx1) = ((2 : ℝ) / 1)))) then (((d.waitCost) * (x.assigned idx0 idx1 idx2)) * ((d.fixedStart idx1) - (d.release idx2))) else (0 : ℝ)))))) - (∑ idx0 : Fin p.od, (∑ idx1 : Fin p.train, (∑ idx2 : Fin p.cargo, (if (((d.belongs idx0 idx1) = true) ∧ ((d.mode idx1) = ((3 : ℝ) / 1))) then (((d.waitCost) * (x.assigned idx0 idx1 idx2)) * ((x.departure idx1) - (d.release idx2))) else (0 : ℝ))))))

noncomputable def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => trainData p d ∧ stationData p d ∧ deadlineData p d
  feasible := fun d x => demandLimit p d x ∧ selectedLoad p d x ∧ stationCapacity p d x ∧ trainCapacity p d x ∧ handlingCapacity p d x ∧ fixedAvailability p d x ∧ fixedDeadline p d x ∧ coachLink p d x ∧ coachLimit p d x ∧ coachLoad p d x ∧ dedicatedUse p d x ∧ dedicatedAvailability p d x ∧ originFlow p d x ∧ destinationFlow p d x ∧ incomingVisit p d x ∧ outgoingVisit p d x ∧ stationOrder p d x ∧ dedicatedDeadline p d x ∧ sectionLoad p d x ∧ quantityDomain p d x ∧ coachDomain p d x ∧ assignmentDomain p d x ∧ routeDomains p d x ∧ departureDomain p d x ∧ orderDomain p d x ∧ odEligibility p d x ∧ timeEligibility p d x ∧ inactiveCoordinates p d x
  observe := fun _ x => x
  value := fun d x => netProfit p d x
  sense := .max

end WholeReference
