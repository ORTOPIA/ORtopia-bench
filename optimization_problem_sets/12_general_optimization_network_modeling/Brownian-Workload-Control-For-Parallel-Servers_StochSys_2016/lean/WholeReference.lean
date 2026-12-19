import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Exp

namespace WholeReference
set_option autoImplicit false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
open scoped BigOperators

-- P0506 · 按式 (4.7)、(7.2) 比较所选滤过概率空间与累计控制。Space 编码允许的各空间和给定漂移、协方差的布朗运动，样本点统一编码为 Omega。采用定义 7.2 已选好的控制矩阵与成本向量。适应性、几乎必然性、非负半轴上的右连续有左极限性质、积分与期望共用。Cost 表示非负扩展实数。
structure Parameter where
  nAxis : Nat
  Space : Type
  Omega : Type
  Cost : Type

structure Input (p : Parameter) where
  discount : ℝ
  holding : ((Fin p.nAxis) → ℝ)
  matrix : ((Fin p.nAxis) → ((Fin p.nAxis) → ℝ))
  brownian : (p.Space → ((Fin p.nAxis) → (p.Omega → (ℝ → ℝ))))
  almostSure : (p.Space → ((p.Omega → Prop) → Prop))
  adapted : (p.Space → ((p.Omega → (ℝ → ℝ)) → Prop))
  cadlag : ((ℝ → ℝ) → Prop)
  expect : (p.Space → ((p.Omega → p.Cost) → p.Cost))
  integral : ((ℝ → ℝ) → p.Cost)

structure Plan (p : Parameter) where
  space : p.Space
  control : ((Fin p.nAxis) → (p.Omega → (ℝ → ℝ)))

abbrev Value (p : Parameter) := p.Cost

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d =>
    ((p.nAxis > 0) ∧ (d.discount > 0)) ∧
    (∀ v0 : (Fin p.nAxis), (((d.holding v0) > 0) ∧ ((d.matrix v0 v0) > 0) ∧ ((∑ v1 : (Fin p.nAxis), ((d.holding v1) * (d.matrix v1 v0))) > 0))) ∧
    (∀ v0 : (Fin p.nAxis), (∀ v1 : (Fin p.nAxis), (((v1 ≠ v0) → ((d.matrix v1 v0) ≤ 0)) ∧ (∀ v2 : (Fin p.nAxis), ((((d.matrix v1 v0) < 0) ∧ ((d.matrix v2 v0) < 0)) → (v1 = v2)))))) ∧
    (∀ v0 : p.Space, (∀ v1 : (Fin p.nAxis), ((d.adapted v0 (d.brownian v0 v1)) ∧ (d.almostSure v0 (fun v2 : p.Omega => ((d.brownian v0 v1 v2 0) = 0))))))
  feasible := fun d x =>
    (∀ v0 : (Fin p.nAxis), ((d.adapted x.space (x.control v0)) ∧ (d.adapted x.space (fun v1 : p.Omega => (fun v2 : ℝ => ((d.brownian x.space v0 v1 v2) + (∑ v3 : (Fin p.nAxis), ((d.matrix v0 v3) * (x.control v3 v1 v2))))))))) ∧
    (∀ v0 : (Fin p.nAxis), (∀ v1 : p.Omega, ((d.cadlag (x.control v0 v1)) ∧ (d.cadlag (fun v2 : ℝ => ((d.brownian x.space v0 v1 v2) + (∑ v3 : (Fin p.nAxis), ((d.matrix v0 v3) * (x.control v3 v1 v2))))))))) ∧
    (d.almostSure x.space (fun v0 : p.Omega => (∀ v1 : (Fin p.nAxis), (((x.control v1 v0 0) ≥ 0) ∧ (∀ v2 : ℝ, ((v2 ≥ 0) → ((((d.brownian x.space v1 v0 v2) + (∑ v3 : (Fin p.nAxis), ((d.matrix v1 v3) * (x.control v3 v0 v2)))) ≥ 0) ∧ (∀ v3 : ℝ, (((0 ≤ v3) ∧ (v3 ≤ v2)) → ((x.control v1 v0 v3) ≤ (x.control v1 v0 v2)))))))))))
  observe := fun _ x => x
  value := fun d x =>
    (d.expect x.space (fun v0 : p.Omega => (d.integral (fun v1 : ℝ => ((Real.exp ((-d.discount) * v1)) * (∑ v2 : (Fin p.nAxis), ((d.holding v2) * ((d.brownian x.space v2 v0 v1) + (∑ v3 : (Fin p.nAxis), ((d.matrix v2 v3) * (x.control v3 v0 v1)))))))))))
  sense := .min

end
end WholeReference
