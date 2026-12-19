import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
set_option autoImplicit false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
open scoped BigOperators

-- P0515 · 采用销售前可见历史上的价格向量策略，允许连续价格域。共同输入给出价格域、需求曲线、依价的鞅差扰动与受控概率核。检查库存递推，按实际库存封顶的销量计算收入。
structure Parameter where
  nPeriod : Nat
  nItem : Nat
  Hist : Type
  Omega : Type

structure Input (p : Parameter) where
  initial : ((Fin p.nItem) → ℝ)
  inMenu : (((Fin p.nItem) → ℝ) → Prop)
  rate : (((Fin p.nItem) → ℝ) → ((Fin p.nItem) → ℝ))
  noise : (p.Omega → ((Fin p.nPeriod) → (((Fin p.nItem) → ℝ) → ((Fin p.nItem) → ℝ))))
  observed : ((p.Hist → ((Fin p.nItem) → ℝ)) → (p.Omega → ((Fin p.nPeriod) → p.Hist)))
  stock : ((p.Hist → ((Fin p.nItem) → ℝ)) → (p.Omega → (Nat → ((Fin p.nItem) → ℝ))))
  almostSure : ((p.Hist → ((Fin p.nItem) → ℝ)) → ((p.Omega → Prop) → Prop))
  expect : ((p.Hist → ((Fin p.nItem) → ℝ)) → ((p.Omega → ℝ) → ℝ))

structure Plan (p : Parameter) where
  post : (p.Hist → ((Fin p.nItem) → ℝ))

abbrev Value (_ : Parameter) := ℝ

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d =>
    (p.nPeriod > 0) ∧
    (p.nItem > 0) ∧
    (∀ v0 : (Fin p.nItem), ((d.initial v0) ≥ 0)) ∧
    (∀ v0 : ((Fin p.nItem) → ℝ), ((d.inMenu v0) → (∀ v1 : (Fin p.nItem), (((v0 v1) ≥ 0) ∧ ((d.rate v0 v1) ≥ 0)))))
  feasible := fun d x =>
    (∀ v0 : p.Hist, (d.inMenu (x.post v0))) ∧
    (d.almostSure x.post (fun v0 : p.Omega => ((∀ v1 : (Fin p.nItem), ((d.stock x.post v0 0 v1) = (d.initial v1))) ∧ (∀ v1 : (Fin p.nPeriod), (∀ v2 : (Fin p.nItem), ((d.stock x.post v0 ((Fin.val v1) + 1) v2) = (max 0 ((d.stock x.post v0 (Fin.val v1) v2) - ((d.rate (x.post (d.observed x.post v0 v1)) v2) + (d.noise v0 v1 (x.post (d.observed x.post v0 v1)) v2))))))))))
  observe := fun _ x => x
  value := fun d x =>
    (d.expect x.post (fun v0 : p.Omega => (∑ v1 : (Fin p.nPeriod), (∑ v2 : (Fin p.nItem), ((x.post (d.observed x.post v0 v1) v2) * (min ((d.rate (x.post (d.observed x.post v0 v1)) v2) + (d.noise v0 v1 (x.post (d.observed x.post v0 v1)) v2)) (d.stock x.post v0 (Fin.val v1) v2)))))))
  sense := .max

end
end WholeReference
