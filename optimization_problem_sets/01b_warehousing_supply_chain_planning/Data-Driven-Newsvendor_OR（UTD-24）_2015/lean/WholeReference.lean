import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Data.ENNReal.Basic

namespace WholeReference
set_option autoImplicit false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable

-- P0535 · 公开方案是看过历史后确定的非负订货量。样本的独立同分布条件与真实需求律的非负积分算子由双方共享，真实期望只用于评测，决策者不能查询。目标允许正无穷。需求可为负，按总体期望成本核对，不用经验分位数替代总体目标。
structure Parameter where
  nSample : Nat

structure Input (p : Parameter) where
  underage : ℝ
  overage : ℝ
  history : ((Fin p.nSample) → ℝ)
  trueExpectation : ((ℝ → ℝ) → ENNReal)
  iidHistory : (((Fin p.nSample) → ℝ) → (((ℝ → ℝ) → ENNReal) → Prop))

structure Plan (p : Parameter) where
  order : ℝ

abbrev Value (_ : Parameter) := ENNReal

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d =>
    ((p.nSample > 0) ∧ (d.underage > 0) ∧ (d.overage > 0)) ∧
    (d.iidHistory d.history d.trueExpectation)
  feasible := fun _ x =>
    (x.order ≥ 0)
  observe := fun _ x => x
  value := fun d x =>
    (d.trueExpectation (fun v0 : ℝ => ((d.underage * (max 0 (v0 - x.order))) + (d.overage * (max 0 (x.order - v0))))))
  sense := .min

end
end WholeReference
