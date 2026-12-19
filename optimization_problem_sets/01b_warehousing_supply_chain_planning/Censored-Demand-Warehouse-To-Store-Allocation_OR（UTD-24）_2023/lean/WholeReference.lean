import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
set_option autoImplicit false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
open scoped BigOperators

-- P0514 · 以发货量为决策，补货后水平由期初库存加发货量得到。共同的需求分布与观测历史树确定期望及几乎处处的含义。每期只用发货量及截尾销量更新可见记录，采用全季库存限制和含仓库期末处置的总成本。
structure Parameter where
  nPeriod : Nat
  nStore : Nat
  Hist : Type
  Omega : Type

structure Input (p : Parameter) where
  warehouse : ℝ
  disposal : ℝ
  holding : ((Fin p.nStore) → ℝ)
  penalty : ((Fin p.nStore) → ℝ)
  shipping : ((Fin p.nStore) → ℝ)
  initial : p.Hist
  opening : (p.Hist → ((Fin p.nStore) → ℝ))
  demand : (p.Omega → ((Fin p.nPeriod) → ((Fin p.nStore) → ℝ)))
  history : ((p.Hist → ((Fin p.nStore) → ℝ)) → (p.Omega → (Nat → p.Hist)))
  advance : (p.Hist → (((Fin p.nStore) → ℝ) → (((Fin p.nStore) → ℝ) → p.Hist)))
  almostSure : ((p.Hist → ((Fin p.nStore) → ℝ)) → ((p.Omega → Prop) → Prop))
  expect : ((p.Hist → ((Fin p.nStore) → ℝ)) → ((p.Omega → ℝ) → ℝ))

structure Plan (p : Parameter) where
  ship : (p.Hist → ((Fin p.nStore) → ℝ))

abbrev Value (_ : Parameter) := ℝ

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d =>
    (p.nPeriod > 0) ∧
    (p.nStore > 0) ∧
    (d.warehouse ≥ 0) ∧
    (∀ v0 : (Fin p.nStore), (((d.holding v0) > 0) ∧ ((d.penalty v0) > 0) ∧ ((d.shipping v0) ≥ 0) ∧ ((d.opening d.initial v0) ≥ 0)))
  feasible := fun d x =>
    (d.almostSure x.ship (fun v0 : p.Omega => (((d.history x.ship v0 0) = d.initial) ∧ ((∑ v1 : (Fin p.nPeriod), (∑ v2 : (Fin p.nStore), (x.ship (d.history x.ship v0 (Fin.val v1)) v2))) ≤ d.warehouse) ∧ (∀ v1 : (Fin p.nPeriod), (((d.history x.ship v0 ((Fin.val v1) + 1)) = (d.advance (d.history x.ship v0 (Fin.val v1)) (x.ship (d.history x.ship v0 (Fin.val v1))) (fun v2 : (Fin p.nStore) => (min ((d.opening (d.history x.ship v0 (Fin.val v1)) v2) + (x.ship (d.history x.ship v0 (Fin.val v1)) v2)) (d.demand v0 v1 v2))))) ∧ (∀ v2 : (Fin p.nStore), (((x.ship (d.history x.ship v0 (Fin.val v1)) v2) ≥ 0) ∧ ((d.opening (d.history x.ship v0 ((Fin.val v1) + 1)) v2) = (max (((d.opening (d.history x.ship v0 (Fin.val v1)) v2) + (x.ship (d.history x.ship v0 (Fin.val v1)) v2)) - (d.demand v0 v1 v2)) 0)))))))))
  observe := fun _ x => x
  value := fun d x =>
    ((∑ v0 : (Fin p.nPeriod), (∑ v1 : (Fin p.nStore), ((d.expect x.ship (fun v2 : p.Omega => (((d.penalty v1) * (max ((d.demand v2 v0 v1) - ((d.opening (d.history x.ship v2 (Fin.val v0)) v1) + (x.ship (d.history x.ship v2 (Fin.val v0)) v1))) 0)) + ((d.holding v1) * (max (((d.opening (d.history x.ship v2 (Fin.val v0)) v1) + (x.ship (d.history x.ship v2 (Fin.val v0)) v1)) - (d.demand v2 v0 v1)) 0))))) + (((d.shipping v1) - d.disposal) * (d.expect x.ship (fun v2 : p.Omega => (x.ship (d.history x.ship v2 (Fin.val v0)) v1))))))) + (d.disposal * d.warehouse))
  sense := .min

end
end WholeReference
