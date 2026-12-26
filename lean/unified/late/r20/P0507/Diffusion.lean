import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp

namespace Diffusion
set_option autoImplicit false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
open scoped BigOperators

-- P0507 · 按式 (16)–(20) 比较整个实向量空间上的平稳马尔可夫调度策略。trajectory 是共享的加性布朗噪声方程强解算子，依次输入初态、对角波动率和漂移函数。策略可测性、非负半轴积分与期望共用，Cost 表示非负扩展实数，不截断状态空间或时间。
structure Parameter where
  nClass : Nat
  Omega : Type
  Cost : Type

structure Input (p : Parameter) where
  initial : ((Fin p.nClass) → ℝ)
  mu : ((Fin p.nClass) → ℝ)
  abandon : ((Fin p.nClass) → ℝ)
  share : ((Fin p.nClass) → ℝ)
  holding : ((Fin p.nClass) → ℝ)
  penalty : ((Fin p.nClass) → ℝ)
  theta : ℝ
  discount : ℝ
  measurable : ((((Fin p.nClass) → ℝ) → ((Fin p.nClass) → ℝ)) → Prop)
  trajectory : (((Fin p.nClass) → ℝ) → (((Fin p.nClass) → ℝ) → ((((Fin p.nClass) → ℝ) → ((Fin p.nClass) → ℝ)) → (p.Omega → (ℝ → ((Fin p.nClass) → ℝ))))))
  integral : ((ℝ → ℝ) → p.Cost)
  expect : ((p.Omega → p.Cost) → p.Cost)

structure Plan (p : Parameter) where
  service : (((Fin p.nClass) → ℝ) → ((Fin p.nClass) → ℝ))

abbrev Value (p : Parameter) := p.Cost

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d =>
    ((p.nClass > 0) ∧ (d.discount > 0) ∧ ((∑ v0 : (Fin p.nClass), (d.share v0)) = 1)) ∧
    (∀ v0 : (Fin p.nClass), (((d.mu v0) > 0) ∧ ((d.abandon v0) ≥ 0) ∧ ((d.share v0) > 0) ∧ ((d.holding v0) ≥ 0) ∧ ((d.penalty v0) > 0) ∧ (((d.holding v0) + ((d.abandon v0) * (d.penalty v0))) > 0)))
  feasible := fun d x =>
    (d.measurable x.service) ∧
    (∀ v0 : ((Fin p.nClass) → ℝ), ((∀ v1 : (Fin p.nClass), ((x.service v0 v1) ≤ (v0 v1))) ∧ ((∑ v1 : (Fin p.nClass), (x.service v0 v1)) = (min (∑ v1 : (Fin p.nClass), (v0 v1)) 0))))
  observe := fun _ x => x
  value := fun d x =>
    (d.expect (fun v0 : p.Omega => (d.integral (fun v1 : ℝ => ((Real.exp ((-d.discount) * v1)) * (∑ v2 : (Fin p.nClass), (((d.holding v2) + ((d.abandon v2) * (d.penalty v2))) * (((d.trajectory d.initial (fun v3 : (Fin p.nClass) => (Real.sqrt ((2 * (d.mu v3)) * (d.share v3)))) (fun v3 : ((Fin p.nClass) → ℝ) => (fun v4 : (Fin p.nClass) => ((((-d.theta) * (d.mu v4)) - ((d.abandon v4) * ((v3 v4) - (x.service v3 v4)))) - ((d.mu v4) * (x.service v3 v4))))) v0 v1) v2) - (x.service (d.trajectory d.initial (fun v3 : (Fin p.nClass) => (Real.sqrt ((2 * (d.mu v3)) * (d.share v3)))) (fun v3 : ((Fin p.nClass) → ℝ) => (fun v4 : (Fin p.nClass) => ((((-d.theta) * (d.mu v4)) - ((d.abandon v4) * ((v3 v4) - (x.service v3 v4)))) - ((d.mu v4) * (x.service v3 v4))))) v0 v1) v2)))))))))
  sense := .min

end
end Diffusion
