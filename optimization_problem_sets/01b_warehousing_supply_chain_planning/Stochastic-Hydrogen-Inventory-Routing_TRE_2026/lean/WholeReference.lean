import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
set_option autoImplicit false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
open scoped BigOperators

-- P0501 · 按式 (1)–(9) 对给定期初库存比较库存状态和各日外售、配送及派车路径。同日同库存的行动须相同。共享独立平稳供需过程和期望算子。平均算子取前 T 项的算术均值在 T 趋于无穷时的极限，仅比较该极限存在且有限的策略。
structure Parameter where
  Omega : Type
  nCustomer : Nat

structure Input (p : Parameter) where
  depotCapacity : ℝ
  initialDepot : ℝ
  truckCapacity : ℝ
  fixedCost : ℝ
  distanceCost : ℝ
  salePrice : ℝ
  supplierHolding : ℝ
  customerHolding : ℝ
  lostPenalty : ℝ
  fleet : Nat
  capacity : ((Fin p.nCustomer) → ℝ)
  initialStock : ((Fin p.nCustomer) → ℝ)
  distance : ((Fin p.nCustomer) → ℝ)
  production : (p.Omega → (Nat → ℝ))
  demand : (p.Omega → (Nat → ((Fin p.nCustomer) → ℝ)))
  expect : ((p.Omega → ℝ) → ℝ)
  averageLimit : ((Nat → ℝ) → ℝ)
  hasAverageLimit : ((Nat → ℝ) → Prop)

structure Plan (p : Parameter) where
  depot : (p.Omega → (Nat → ℝ))
  sell : (p.Omega → (Nat → ℝ))
  stock : (p.Omega → (Nat → ((Fin p.nCustomer) → ℝ)))
  ship : (p.Omega → (Nat → ((Fin p.nCustomer) → ℝ)))
  trucks : (p.Omega → (Nat → ((Fin p.nCustomer) → Nat)))

abbrev Value (_ : Parameter) := ℝ

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d =>
    (p.nCustomer > 0) ∧
    ((d.initialDepot ≥ 0) ∧ (d.initialDepot ≤ d.depotCapacity) ∧ (d.truckCapacity > 0)) ∧
    (∀ v0 : (Fin p.nCustomer), (((d.initialStock v0) ≥ 0) ∧ ((d.initialStock v0) ≤ (d.capacity v0)) ∧ ((d.distance v0) ≥ 0))) ∧
    (∀ v0 : p.Omega, (∀ v1 : Nat, (((d.production v0 v1) ≥ 0) ∧ (∀ v2 : (Fin p.nCustomer), ((d.demand v0 v1 v2) ≥ 0)))))
  feasible := fun d x =>
    (∀ v0 : p.Omega, (((x.depot v0 0) = d.initialDepot) ∧ (∀ v1 : (Fin p.nCustomer), ((x.stock v0 0 v1) = (d.initialStock v1))))) ∧
    (∀ v0 : p.Omega, (∀ v1 : Nat, (((x.sell v0 v1) ≥ 0) ∧ (((x.sell v0 v1) + (∑ v2 : (Fin p.nCustomer), (x.ship v0 v1 v2))) ≤ (x.depot v0 v1)) ∧ ((∑ v2 : (Fin p.nCustomer), (x.trucks v0 v1 v2)) ≤ d.fleet)))) ∧
    (∀ v0 : p.Omega, (∀ v1 : Nat, (∀ v2 : (Fin p.nCustomer), (((x.ship v0 v1 v2) ≥ 0) ∧ ((x.ship v0 v1 v2) ≤ (d.truckCapacity * (↑((x.trucks v0 v1 v2)) : ℝ))) ∧ (((x.stock v0 v1 v2) + (x.ship v0 v1 v2)) ≤ (d.capacity v2)))))) ∧
    (∀ v0 : p.Omega, (∀ v1 : Nat, (((x.depot v0 (v1 + 1)) = (min (((x.depot v0 v1) - ((x.sell v0 v1) + (∑ v2 : (Fin p.nCustomer), (x.ship v0 v1 v2)))) + (d.production v0 v1)) d.depotCapacity)) ∧ (∀ v2 : (Fin p.nCustomer), ((x.stock v0 (v1 + 1) v2) = (max (((x.stock v0 v1 v2) + (x.ship v0 v1 v2)) - (d.demand v0 v1 v2)) 0)))))) ∧
    (∀ v0 : p.Omega, (∀ v1 : p.Omega, (∀ v2 : Nat, ((((x.depot v0 v2) = (x.depot v1 v2)) ∧ ((x.stock v0 v2) = (x.stock v1 v2))) → (((x.sell v0 v2) = (x.sell v1 v2)) ∧ ((x.ship v0 v2) = (x.ship v1 v2)) ∧ ((x.trucks v0 v2) = (x.trucks v1 v2))))))) ∧
    (d.hasAverageLimit (fun v0 : Nat => (d.expect (fun v1 : p.Omega => ((((((-d.salePrice) * (x.sell v1 v0)) + (∑ v2 : (Fin p.nCustomer), ((↑((x.trucks v1 v0 v2)) : ℝ) * (d.fixedCost + ((2 * d.distanceCost) * (d.distance v2)))))) - (d.salePrice * (max ((((x.depot v1 v0) - ((x.sell v1 v0) + (∑ v2 : (Fin p.nCustomer), (x.ship v1 v0 v2)))) + (d.production v1 v0)) - d.depotCapacity) 0))) + (d.supplierHolding * (x.depot v1 (v0 + 1)))) + (∑ v2 : (Fin p.nCustomer), ((d.customerHolding * (x.stock v1 (v0 + 1) v2)) + (d.lostPenalty * (max (-(((x.stock v1 v0 v2) + (x.ship v1 v0 v2)) - (d.demand v1 v0 v2))) 0)))))))))
  observe := fun _ x => x
  value := fun d x =>
    (d.averageLimit (fun v0 : Nat => (d.expect (fun v1 : p.Omega => ((((((-d.salePrice) * (x.sell v1 v0)) + (∑ v2 : (Fin p.nCustomer), ((↑((x.trucks v1 v0 v2)) : ℝ) * (d.fixedCost + ((2 * d.distanceCost) * (d.distance v2)))))) - (d.salePrice * (max ((((x.depot v1 v0) - ((x.sell v1 v0) + (∑ v2 : (Fin p.nCustomer), (x.ship v1 v0 v2)))) + (d.production v1 v0)) - d.depotCapacity) 0))) + (d.supplierHolding * (x.depot v1 (v0 + 1)))) + (∑ v2 : (Fin p.nCustomer), ((d.customerHolding * (x.stock v1 (v0 + 1) v2)) + (d.lostPenalty * (max (-(((x.stock v1 v0 v2) + (x.ship v1 v0 v2)) - (d.demand v1 v0 v2))) 0)))))))))
  sense := .min

end
end WholeReference
