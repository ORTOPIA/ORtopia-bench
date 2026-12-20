import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
set_option autoImplicit false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
open scoped BigOperators

-- P0521 · 按情景树展开式 (8) 检查整数增购、服务分配及条件风险价值的线性化。各子节点共享父节点的风险阈值，超额基于完整当期成本。未使用的叶节点阈值与根节点超额补零。
structure Parameter where
  nNode : Nat
  nFacility : Nat
  nSite : Nat

structure Input (p : Parameter) where
  root : (Fin p.nNode)
  stages : Nat
  stage : ((Fin p.nNode) → Nat)
  parent : ((Fin p.nNode) → (Fin p.nNode))
  ancestor : ((Fin p.nNode) → ((Fin p.nNode) → Prop))
  probability : ((Fin p.nNode) → ℝ)
  maintain : (Nat → ((Fin p.nFacility) → ℝ))
  capacity : (Nat → ((Fin p.nFacility) → ℝ))
  service : (Nat → ((Fin p.nFacility) → ((Fin p.nSite) → ℝ)))
  demand : ((Fin p.nNode) → ((Fin p.nSite) → ℝ))
  weight : (Nat → ℝ)
  confidence : (Nat → ℝ)

structure Plan (p : Parameter) where
  acquire : ((Fin p.nNode) → ((Fin p.nFacility) → Nat))
  allocate : ((Fin p.nNode) → ((Fin p.nFacility) → ((Fin p.nSite) → ℝ)))
  threshold : ((Fin p.nNode) → ℝ)
  excess : ((Fin p.nNode) → ℝ)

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
    (p.nSite > 0) ∧
    (∀ v0 : (Fin p.nNode), (∀ v1 : (Fin p.nSite), ((d.demand v0 v1) ≥ 0))) ∧
    (∀ v0 : (Fin p.nNode), (∀ v1 : (Fin p.nNode), (((v0 ≠ d.root) ∧ (v1 ≠ d.root) ∧ (v0 ≠ v1) ∧ ((d.parent v0) = (d.parent v1))) → (∃ v2 : (Fin p.nSite), ((d.demand v0 v2) ≠ (d.demand v1 v2)))))) ∧
    (∀ v0 : (Fin p.nNode), (∀ v1 : (Fin p.nFacility), ((d.capacity (d.stage v0) v1) > 0))) ∧
    (∀ v0 : (Fin p.nNode), ((v0 ≠ d.root) → ((0 ≤ (d.weight (d.stage v0))) ∧ ((d.weight (d.stage v0)) ≤ 1) ∧ (0 < (d.confidence (d.stage v0))) ∧ ((d.confidence (d.stage v0)) < 1))))
  feasible := fun d x =>
    (∀ v0 : (Fin p.nNode), (∀ v1 : (Fin p.nFacility), (∀ v2 : (Fin p.nSite), ((x.allocate v0 v1 v2) ≥ 0)))) ∧
    (∀ v0 : (Fin p.nNode), (∀ v1 : (Fin p.nSite), ((∑ v2 : (Fin p.nFacility), (x.allocate v0 v2 v1)) = (d.demand v0 v1)))) ∧
    (∀ v0 : (Fin p.nNode), (∀ v1 : (Fin p.nFacility), ((∑ v2 : (Fin p.nSite), (x.allocate v0 v1 v2)) ≤ ((d.capacity (d.stage v0) v1) * (∑ v2 : (Fin p.nNode), (if (d.ancestor v2 v0) then (↑((x.acquire v2 v1)) : ℝ) else 0)))))) ∧
    (∀ v0 : (Fin p.nNode), (((d.stage v0) = d.stages) → ((x.threshold v0) = 0))) ∧
    ((x.excess d.root) = 0) ∧
    (∀ v0 : (Fin p.nNode), ((v0 ≠ d.root) → (((x.excess v0) ≥ 0) ∧ (((x.excess v0) + (x.threshold (d.parent v0))) ≥ ((∑ v1 : (Fin p.nFacility), ((d.maintain (d.stage v0) v1) * (∑ v2 : (Fin p.nNode), (if (d.ancestor v2 v0) then (↑((x.acquire v2 v1)) : ℝ) else 0)))) + (∑ v1 : (Fin p.nFacility), (∑ v2 : (Fin p.nSite), ((d.service (d.stage v0) v1 v2) * (x.allocate v0 v1 v2)))))))))
  observe := fun _ x => x
  value := fun d x =>
    (∑ v0 : (Fin p.nNode), ((d.probability v0) * (((if (v0 = d.root) then ((∑ v1 : (Fin p.nFacility), ((d.maintain (d.stage v0) v1) * (∑ v2 : (Fin p.nNode), (if (d.ancestor v2 v0) then (↑((x.acquire v2 v1)) : ℝ) else 0)))) + (∑ v1 : (Fin p.nFacility), (∑ v2 : (Fin p.nSite), ((d.service (d.stage v0) v1 v2) * (x.allocate v0 v1 v2))))) else ((1 - (d.weight (d.stage v0))) * ((∑ v1 : (Fin p.nFacility), ((d.maintain (d.stage v0) v1) * (∑ v2 : (Fin p.nNode), (if (d.ancestor v2 v0) then (↑((x.acquire v2 v1)) : ℝ) else 0)))) + (∑ v1 : (Fin p.nFacility), (∑ v2 : (Fin p.nSite), ((d.service (d.stage v0) v1 v2) * (x.allocate v0 v1 v2))))))) + (if ((d.stage v0) = d.stages) then 0 else ((d.weight ((d.stage v0) + 1)) * (x.threshold v0)))) + (if (v0 = d.root) then 0 else (((d.weight (d.stage v0)) / (1 - (d.confidence (d.stage v0)))) * (x.excess v0))))))
  sense := .min

end
end WholeReference
