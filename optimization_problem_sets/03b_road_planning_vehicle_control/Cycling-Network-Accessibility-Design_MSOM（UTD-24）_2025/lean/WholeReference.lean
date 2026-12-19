import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

-- Generated from this problem's ModelSpec.json, grounded in mathematical_model.tex.
namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
set_option linter.unusedVariables false

structure Parameter where
  edge : Nat
  node : Nat
  pair : Nat
  balance : Nat

structure Input (p : Parameter) where
  candidate : Fin p.edge → Bool
  incoming : Fin p.node → Fin p.edge → Bool
  outgoing : Fin p.node → Fin p.edge → Bool
  weight : Fin p.pair → ℝ
  edgeCost : Fin p.edge → ℝ
  nodeCost : Fin p.node → ℝ
  edgeBudget : ℝ
  nodeBudget : ℝ
  coefficient : Fin p.balance → Fin p.edge → ℝ
  rhs : Fin p.pair → Fin p.balance → ℝ
  travel : Fin p.edge → ℝ
  slopeOne : ℝ
  slopeTwo : ℝ
  breakpoint : ℝ

structure Plan (p : Parameter) where
  flow : Fin p.pair → Fin p.edge → ℝ
  performance : Fin p.pair → ℝ
  buildEdge : Fin p.edge → ℝ
  buildNode : Fin p.node → ℝ

abbrev Value (_ : Parameter) := ℝ

-- 指定流入和流出路段都属于候选路段集合
noncomputable def validGroups (p : Parameter) (d : Input p) : Prop :=
  by classical exact (∀ idx0 : Fin p.node, (∀ idx1 : Fin p.edge, ((((d.incoming idx0 idx1) = true) → ((d.candidate idx1) = true)) ∧ (((d.outgoing idx0 idx1) = true) → ((d.candidate idx1) = true)))))

-- 第一段斜率不大于第二段斜率
noncomputable def orderedSlopes (p : Parameter) (d : Input p) : Prop :=
  by classical exact ((d.slopeOne) ≤ (d.slopeTwo))

-- 起讫点对权重非负
noncomputable def validWeights (p : Parameter) (d : Input p) : Prop :=
  by classical exact (∀ idx0 : Fin p.pair, ((0 : ℝ) ≤ (d.weight idx0)))

-- 路段改造支出不超过路段预算
noncomputable def edgeSpending (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact ((∑ idx0 : Fin p.edge, (if ((d.candidate idx0) = true) then ((d.edgeCost idx0) * (x.buildEdge idx0)) else (0 : ℝ))) ≤ (d.edgeBudget))

-- 节点改造支出不超过节点预算
noncomputable def nodeSpending (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact ((∑ idx0 : Fin p.node, ((d.nodeCost idx0) * (x.buildNode idx0))) ≤ (d.nodeBudget))

-- 每对起讫点满足各行流量平衡
noncomputable def flowBalance (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.pair, (∀ idx1 : Fin p.balance, ((∑ idx2 : Fin p.edge, ((d.coefficient idx1 idx2) * (x.flow idx0 idx2))) = (d.rhs idx0 idx1))))

-- 候选路段流量不超过自身改造选择
noncomputable def edgeLink (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.pair, (∀ idx1 : Fin p.edge, (((d.candidate idx1) = true) → ((x.flow idx0 idx1) ≤ (x.buildEdge idx1)))))

-- 每条指定流入路段受各关联候选路段和节点选择共同限制
noncomputable def nodeLink (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.node, (∀ idx1 : Fin p.pair, (∀ idx2 : Fin p.edge, (∀ idx3 : Fin p.edge, (((d.incoming idx0 idx2) = true) → ((((d.incoming idx0 idx3) = true) → ((x.flow idx1 idx2) ≤ ((x.buildEdge idx3) + (x.buildNode idx0)))) ∧ (((d.outgoing idx0 idx3) = true) → ((x.flow idx1 idx2) ≤ ((x.buildEdge idx3) + (x.buildNode idx0))))))))))

-- 性能值不超过第一段仿射上界
noncomputable def firstPiece (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.pair, ((x.performance idx0) ≤ ((1 : ℝ) - ((d.slopeOne) * (∑ idx1 : Fin p.edge, ((d.travel idx1) * (x.flow idx0 idx1)))))))

-- 性能值不超过断点确定的第二段仿射上界
noncomputable def secondPiece (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.pair, ((x.performance idx0) ≤ (((1 : ℝ) + (((d.slopeTwo) - (d.slopeOne)) * (d.breakpoint))) - ((d.slopeTwo) * (∑ idx1 : Fin p.edge, ((d.travel idx1) * (x.flow idx0 idx1)))))))

-- 性能值非负
noncomputable def valueDomain (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.pair, ((0 : ℝ) ≤ (x.performance idx0)))

-- 每条路段的流量处于零到一之间
noncomputable def flowDomain (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.pair, (∀ idx1 : Fin p.edge, (((0 : ℝ) ≤ (x.flow idx0 idx1)) ∧ ((x.flow idx0 idx1) ≤ (1 : ℝ)))))

-- 候选路段改造为二元且非候选坐标补零
noncomputable def edgeDomain (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.edge, (((x.buildEdge idx0) = 0 ∨ (x.buildEdge idx0) = 1) ∧ (((d.candidate idx0) = false) → ((x.buildEdge idx0) = (0 : ℝ)))))

-- 节点改造为二元
noncomputable def nodeDomain (p : Parameter) (d : Input p) (x : Plan p) : Prop :=
  by classical exact (∀ idx0 : Fin p.node, ((x.buildNode idx0) = 0 ∨ (x.buildNode idx0) = 1))

-- 最大化各起讫点对的加权性能总和
noncomputable def accessibility (p : Parameter) (d : Input p) (x : Plan p) : ℝ :=
  by classical exact (∑ idx0 : Fin p.pair, ((d.weight idx0) * (x.performance idx0)))

noncomputable def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => validGroups p d ∧ orderedSlopes p d ∧ validWeights p d
  feasible := fun d x => edgeSpending p d x ∧ nodeSpending p d x ∧ flowBalance p d x ∧ edgeLink p d x ∧ nodeLink p d x ∧ firstPiece p d x ∧ secondPiece p d x ∧ valueDomain p d x ∧ flowDomain p d x ∧ edgeDomain p d x ∧ nodeDomain p d x
  observe := fun _ x => x
  value := fun d x => accessibility p d x
  sense := .max

end WholeReference
