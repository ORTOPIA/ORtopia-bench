import ModelJudge
import Mathlib.Data.Real.Basic

namespace WholeReference
set_option autoImplicit false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable

-- P0519 · 只比较固定的非负目标，给定目标诱导的库存和订单过程。采用正提前期，因为零提前期缺少首期预测所需的前一期期末库存。条件期望以收货后库存及在途订单为条件，按原题共享需求过程、条件分布、期望和上极限。按每期持有与流失费用评价无限期平均成本。
structure Parameter where
  Omega : Type

structure Input (p : Parameter) where
  lead : Nat
  holding : ℝ
  penalty : ℝ
  meanDemand : ℝ
  demand : (p.Omega → (Nat → ℝ))
  stock : (ℝ → (p.Omega → (Nat → ℝ)))
  arrival : (ℝ → (p.Omega → (Nat → ℝ)))
  conditional : ((p.Omega → ℝ) → ((p.Omega → (Nat → ℝ)) → ((p.Omega → ℝ) → (p.Omega → ℝ))))
  prefixSum : (Nat → ((Nat → ℝ) → ℝ))
  limsup : ((Nat → ℝ) → ℝ)
  almostSure : ((p.Omega → Prop) → Prop)
  expect : ((p.Omega → ℝ) → ℝ)

structure Plan (p : Parameter) where
  target : ℝ

abbrev Value (_ : Parameter) := ℝ

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d =>
    (d.lead > 0) ∧
    (d.holding > 0) ∧
    (d.penalty > 0) ∧
    (d.meanDemand ≥ 0) ∧
    (∀ v0 : Nat, ((d.expect (fun v1 : p.Omega => (d.demand v1 v0))) = d.meanDemand)) ∧
    (∀ v0 : (Nat → ℝ), (((d.prefixSum 0 v0) = 0) ∧ (∀ v1 : Nat, ((d.prefixSum (v1 + 1) v0) = ((d.prefixSum v1 v0) + (v0 v1))))))
  feasible := fun d x =>
    (x.target ≥ 0) ∧
    (d.almostSure (fun v0 : p.Omega => (((d.stock x.target v0 0) = 0) ∧ (∀ v1 : Nat, (((v1 < d.lead) → ((d.arrival x.target v0 v1) = 0)) ∧ ((d.stock x.target v0 v1) ≥ 0) ∧ ((d.arrival x.target v0 v1) ≥ 0) ∧ ((d.stock x.target v0 (v1 + 1)) = ((max ((d.stock x.target v0 v1) - (d.demand v0 v1)) 0) + (d.arrival x.target v0 (v1 + 1)))) ∧ ((d.arrival x.target v0 (v1 + d.lead)) = (max (x.target - (d.conditional (fun v2 : p.Omega => (d.stock x.target v2 v1)) (fun v2 : p.Omega => (fun v3 : Nat => (if ((v3 + 1) < d.lead) then (d.arrival x.target v2 ((v1 + 1) + v3)) else 0))) (fun v2 : p.Omega => (max ((d.stock x.target v2 ((v1 + d.lead) - 1)) - (d.demand v2 ((v1 + d.lead) - 1))) 0)) v0)) 0)))))))
  observe := fun _ x => x
  value := fun d x =>
    (d.limsup (fun v0 : Nat => (d.expect (fun v1 : p.Omega => ((d.prefixSum (v0 + 1) (fun v2 : Nat => ((d.holding * (max ((d.stock x.target v1 (d.lead + v2)) - (d.demand v1 (d.lead + v2))) 0)) + (d.penalty * (max ((d.demand v1 (d.lead + v2)) - (d.stock x.target v1 (d.lead + v2))) 0))))) / (↑((v0 + 1)) : ℝ))))))
  sense := .min

end
end WholeReference
