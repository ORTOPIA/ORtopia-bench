import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
set_option autoImplicit false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
open scoped BigOperators

-- P0520 · 检查主问题 (12)–(14)。每个节点选择一个可用方案，方案沿路径申请的扩建由相应节点统一批准。可用列集、列内请求和对应最优运营成本为已知数据，不重复求解生成列的运营子问题。
structure Parameter where
  nNode : Nat
  nFacility : Nat
  nColumn : Nat

structure Input (p : Parameter) where
  root : (Fin p.nNode)
  stages : Nat
  stage : ((Fin p.nNode) → Nat)
  parent : ((Fin p.nNode) → (Fin p.nNode))
  ancestor : ((Fin p.nNode) → ((Fin p.nNode) → Prop))
  probability : ((Fin p.nNode) → ℝ)
  expansionCost : ((Fin p.nNode) → ((Fin p.nFacility) → ℝ))
  operatingCost : ((Fin p.nNode) → ((Fin p.nColumn) → ℝ))
  available : ((Fin p.nNode) → ((Fin p.nColumn) → Prop))
  request : ((Fin p.nNode) → ((Fin p.nColumn) → ((Fin p.nNode) → ((Fin p.nFacility) → ℝ))))

structure Plan (p : Parameter) where
  grant : ((Fin p.nNode) → ((Fin p.nFacility) → ℝ))
  selectPlan : ((Fin p.nNode) → ((Fin p.nColumn) → ℝ))

abbrev Value (_ : Parameter) := ℝ

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d =>
    (p.nNode > 0) ∧
    (p.nFacility > 0) ∧
    (d.stages > 0) ∧
    ((d.stage d.root) = 1) ∧
    ((d.probability d.root) = 1) ∧
    (∀ v0 : (Fin p.nNode), ((1 ≤ (d.stage v0)) ∧ ((d.stage v0) ≤ d.stages) ∧ ((d.probability v0) ≥ 0) ∧ ((d.probability v0) ≤ 1))) ∧
    (∀ v0 : (Fin p.nNode), ((v0 ≠ d.root) → (((d.stage (d.parent v0)) + 1) = (d.stage v0)))) ∧
    (∀ v0 : (Fin p.nNode), (∀ v1 : (Fin p.nNode), ((d.ancestor v1 v0) ↔ ((v1 = v0) ∨ ((v0 ≠ d.root) ∧ (d.ancestor v1 (d.parent v0))))))) ∧
    (∀ v0 : (Fin p.nNode), (((d.stage v0) < d.stages) → ((∃ v1 : (Fin p.nNode), ((v1 ≠ d.root) ∧ ((d.parent v1) = v0))) ∧ ((∑ v1 : (Fin p.nNode), (if ((v1 ≠ d.root) ∧ ((d.parent v1) = v0)) then (d.probability v1) else 0)) = (d.probability v0))))) ∧
    (∀ v0 : (Fin p.nNode), (∃ v1 : (Fin p.nColumn), (d.available v0 v1))) ∧
    (∀ v0 : (Fin p.nNode), (∀ v1 : (Fin p.nColumn), (∀ v2 : (Fin p.nNode), (((d.available v0 v1) ∧ (d.ancestor v2 v0)) → (∀ v3 : (Fin p.nFacility), (((d.request v0 v1 v2 v3) = 0) ∨ ((d.request v0 v1 v2 v3) = 1)))))))
  feasible := fun d x =>
    (∀ v0 : (Fin p.nNode), (∀ v1 : (Fin p.nFacility), (((x.grant v0 v1) = 0) ∨ ((x.grant v0 v1) = 1)))) ∧
    (∀ v0 : (Fin p.nNode), (∀ v1 : (Fin p.nColumn), (((x.selectPlan v0 v1) = 0) ∨ ((d.available v0 v1) ∧ ((x.selectPlan v0 v1) = 1))))) ∧
    (∀ v0 : (Fin p.nNode), ((∑ v1 : (Fin p.nColumn), (x.selectPlan v0 v1)) = 1)) ∧
    (∀ v0 : (Fin p.nNode), (∀ v1 : (Fin p.nNode), ((d.ancestor v1 v0) → (∀ v2 : (Fin p.nFacility), ((∑ v3 : (Fin p.nColumn), ((d.request v0 v3 v1 v2) * (x.selectPlan v0 v3))) ≤ (x.grant v1 v2))))))
  observe := fun _ x => x
  value := fun d x =>
    ((∑ v0 : (Fin p.nNode), ((d.probability v0) * (∑ v1 : (Fin p.nFacility), ((d.expansionCost v0 v1) * (x.grant v0 v1))))) + (∑ v0 : (Fin p.nNode), (∑ v1 : (Fin p.nColumn), (((d.probability v0) * (d.operatingCost v0 v1)) * (x.selectPlan v0 v1)))))
  sense := .min

end
end WholeReference
