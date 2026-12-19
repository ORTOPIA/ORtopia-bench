import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
set_option autoImplicit false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
open scoped BigOperators

-- P0525 · 按到港时的价格与余油实施可测购买策略。价格均值按先验计算，成本按给定初态下的条件联合律取期望，保留价格与耗油的依赖。iterateFuel 按自然数从首港递推。港口从零编号，末港及定义域外的购买量延拓为零，末港允许余油。
structure Parameter where
  World : Type
  nPort : Nat

structure Input (p : Parameter) where
  capacity : ℝ
  initialFuel : ℝ
  firstPrice : ℝ
  lowerPrice : (Nat → ℝ)
  upperPrice : (Nat → ℝ)
  priceMean : (Nat → ℝ)
  minUse : (Nat → ℝ)
  maxUse : (Nat → ℝ)
  price : (p.World → (Nat → ℝ))
  use : (p.World → (Nat → ℝ))
  priorMean : ((p.World → ℝ) → ℝ)
  expectAt : (ℝ → (ℝ → ((p.World → ℝ) → ℝ)))
  almostSureAt : (ℝ → (ℝ → ((p.World → Prop) → Prop)))
  iterateFuel : (ℝ → ((Nat → (ℝ → ℝ)) → (Nat → ℝ)))
  measurablePurchase : ((ℝ → (ℝ → ℝ)) → Prop)

structure Plan (p : Parameter) where
  purchase : (Nat → (ℝ → (ℝ → ℝ)))

abbrev Value (_ : Parameter) := ℝ

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d =>
    ((p.nPort > 0) ∧ (d.capacity ≥ 0) ∧ (d.initialFuel ≥ 0) ∧ (d.initialFuel ≤ d.capacity) ∧ (((d.lowerPrice 0) ≤ d.firstPrice) ∧ (d.firstPrice ≤ (d.upperPrice 0)))) ∧
    (∀ v0 : (Fin p.nPort), ((((d.lowerPrice (Fin.val v0)) ≤ (d.priceMean (Fin.val v0))) ∧ ((d.priceMean (Fin.val v0)) ≤ (d.upperPrice (Fin.val v0)))) ∧ ((d.priceMean (Fin.val v0)) = (d.priorMean (fun v1 : p.World => (d.price v1 (Fin.val v0))))))) ∧
    (∀ v0 : (Nat → (ℝ → ℝ)), (((d.iterateFuel d.initialFuel v0 0) = d.initialFuel) ∧ (∀ v1 : Nat, ((d.iterateFuel d.initialFuel v0 (v1 + 1)) = (v0 v1 (d.iterateFuel d.initialFuel v0 v1)))))) ∧
    (∀ v0 : (Fin p.nPort), ((((Fin.val v0) + 1) < p.nPort) → ((0 ≤ (d.minUse (Fin.val v0))) ∧ ((d.minUse (Fin.val v0)) ≤ (d.maxUse (Fin.val v0)))))) ∧
    (d.almostSureAt d.firstPrice d.initialFuel (fun v0 : p.World => (((d.price v0 0) = d.firstPrice) ∧ (∀ v1 : (Fin p.nPort), ((((d.lowerPrice (Fin.val v1)) ≤ (d.price v0 (Fin.val v1))) ∧ ((d.price v0 (Fin.val v1)) ≤ (d.upperPrice (Fin.val v1)))) ∧ ((((Fin.val v1) + 1) < p.nPort) → (((d.minUse (Fin.val v1)) ≤ (d.use v0 (Fin.val v1))) ∧ ((d.use v0 (Fin.val v1)) ≤ (d.maxUse (Fin.val v1))))))))))
  feasible := fun d x =>
    (∀ v0 : (Fin p.nPort), ((((Fin.val v0) + 1) < p.nPort) → ((d.measurablePurchase (x.purchase (Fin.val v0))) ∧ (∀ v1 : ℝ, (∀ v2 : ℝ, (((((d.lowerPrice (Fin.val v0)) ≤ v1) ∧ (v1 ≤ (d.upperPrice (Fin.val v0)))) ∧ (0 ≤ v2) ∧ (v2 ≤ d.capacity)) → (((max 0 ((d.maxUse (Fin.val v0)) - v2)) ≤ (x.purchase (Fin.val v0) v1 v2)) ∧ ((x.purchase (Fin.val v0) v1 v2) ≤ (d.capacity - v2))))))))) ∧
    (∀ v0 : Nat, (∀ v1 : ℝ, (∀ v2 : ℝ, ((((v0 + 1) ≥ p.nPort) ∨ (¬ (((d.lowerPrice v0) ≤ v1) ∧ (v1 ≤ (d.upperPrice v0)))) ∨ (v2 < 0) ∨ (v2 > d.capacity)) → ((x.purchase v0 v1 v2) = 0))))) ∧
    (d.almostSureAt d.firstPrice d.initialFuel (fun v0 : p.World => (∀ v1 : (Fin p.nPort), ((0 ≤ (d.iterateFuel d.initialFuel (fun v2 : Nat => (fun v3 : ℝ => ((v3 + (x.purchase v2 (d.price v0 v2) v3)) - (d.use v0 v2)))) (Fin.val v1))) ∧ ((d.iterateFuel d.initialFuel (fun v2 : Nat => (fun v3 : ℝ => ((v3 + (x.purchase v2 (d.price v0 v2) v3)) - (d.use v0 v2)))) (Fin.val v1)) ≤ d.capacity)))))
  observe := fun _ x => x
  value := fun d x =>
    (d.expectAt d.firstPrice d.initialFuel (fun v0 : p.World => (∑ v1 : (Fin p.nPort), (if (((Fin.val v1) + 1) < p.nPort) then ((d.price v0 (Fin.val v1)) * (x.purchase (Fin.val v1) (d.price v0 (Fin.val v1)) (d.iterateFuel d.initialFuel (fun v2 : Nat => (fun v3 : ℝ => ((v3 + (x.purchase v2 (d.price v0 v2) v3)) - (d.use v0 v2)))) (Fin.val v1)))) else 0))))
  sense := .min

end
end WholeReference
