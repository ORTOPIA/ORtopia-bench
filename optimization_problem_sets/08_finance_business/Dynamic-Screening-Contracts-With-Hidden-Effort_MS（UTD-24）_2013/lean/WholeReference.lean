import ModelJudge
import Mathlib.Data.Real.Basic

namespace WholeReference
set_option autoImplicit false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable

-- P0510 · 按原始激励与参与约束比较双类型菜单和仅雇用高类型的菜单。后者将空缺合同编码为零，目标取条件利润。History 表示连续时间与历史，observed 依据公开产出，progressive 依据执行者信息。共享递增凹效用及 normalized 算子，后者按给定波动率、实际努力诱导的布朗产出律取归一化折现期望。允许所有可行努力偏离，不检验最优控制偏微分方程。
structure Parameter where
  History : Type

structure Input (p : Parameter) where
  thetaGood : ℝ
  thetaBad : ℝ
  probGood : ℝ
  probBad : ℝ
  reservation : ℝ
  discount : ℝ
  volatility : ℝ
  wageCap : ℝ
  effortMax : ℝ
  utility : (ℝ → ℝ)
  effortCost : (ℝ → ℝ)
  observed : ((p.History → ℝ) → Prop)
  progressive : ((p.History → ℝ) → Prop)
  normalized : (ℝ → (ℝ → ((p.History → ℝ) → ((p.History → ℝ) → ℝ))))

structure Plan (p : Parameter) where
  hireBoth : Prop
  goodWage : (p.History → ℝ)
  goodEffort : (p.History → ℝ)
  badWage : (p.History → ℝ)
  badEffort : (p.History → ℝ)

abbrev Value (_ : Parameter) := ℝ

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d =>
    ((d.thetaGood > d.thetaBad) ∧ (d.probGood ≥ 0) ∧ (d.probBad ≥ 0) ∧ ((d.probGood + d.probBad) = 1)) ∧
    ((d.discount > 0) ∧ (d.volatility > 0) ∧ (d.wageCap ≥ 0) ∧ (d.effortMax > 0)) ∧
    (((d.utility 0) = 0) ∧ ((d.effortCost 0) = 0) ∧ ((d.effortCost d.effortMax) > 0))
  feasible := fun d x =>
    (((d.observed x.goodWage) ∧ (d.observed x.goodEffort) ∧ ((d.progressive x.goodEffort) ∧ (∀ v0 : p.History, (((x.goodEffort v0) = 0) ∨ ((x.goodEffort v0) = d.effortMax)))) ∧ (∀ v0 : p.History, (((x.goodWage v0) ≥ 0) ∧ ((x.goodWage v0) ≤ d.wageCap)))) ∧ ((d.normalized d.discount d.volatility x.goodEffort (fun v0 : p.History => ((d.thetaGood * (d.utility (x.goodWage v0))) - (d.effortCost (x.goodEffort v0))))) ≥ d.reservation)) ∧
    (x.hireBoth → (((d.observed x.badWage) ∧ (d.observed x.badEffort) ∧ ((d.progressive x.badEffort) ∧ (∀ v0 : p.History, (((x.badEffort v0) = 0) ∨ ((x.badEffort v0) = d.effortMax)))) ∧ (∀ v0 : p.History, (((x.badWage v0) ≥ 0) ∧ ((x.badWage v0) ≤ d.wageCap)))) ∧ ((d.normalized d.discount d.volatility x.badEffort (fun v0 : p.History => ((d.thetaBad * (d.utility (x.badWage v0))) - (d.effortCost (x.badEffort v0))))) ≥ d.reservation))) ∧
    ((¬ x.hireBoth) → (∀ v0 : p.History, (((x.badWage v0) = 0) ∧ ((x.badEffort v0) = 0)))) ∧
    (∀ v0 : (p.History → ℝ), (((d.progressive v0) ∧ (∀ v1 : p.History, (((v0 v1) = 0) ∨ ((v0 v1) = d.effortMax)))) → (((d.normalized d.discount d.volatility x.goodEffort (fun v1 : p.History => ((d.thetaGood * (d.utility (x.goodWage v1))) - (d.effortCost (x.goodEffort v1))))) ≥ (d.normalized d.discount d.volatility v0 (fun v1 : p.History => ((d.thetaGood * (d.utility (x.goodWage v1))) - (d.effortCost (v0 v1)))))) ∧ (x.hireBoth → (((d.normalized d.discount d.volatility x.goodEffort (fun v1 : p.History => ((d.thetaGood * (d.utility (x.goodWage v1))) - (d.effortCost (x.goodEffort v1))))) ≥ (d.normalized d.discount d.volatility v0 (fun v1 : p.History => ((d.thetaGood * (d.utility (x.badWage v1))) - (d.effortCost (v0 v1)))))) ∧ ((d.normalized d.discount d.volatility x.badEffort (fun v1 : p.History => ((d.thetaBad * (d.utility (x.badWage v1))) - (d.effortCost (x.badEffort v1))))) ≥ (d.normalized d.discount d.volatility v0 (fun v1 : p.History => ((d.thetaBad * (d.utility (x.badWage v1))) - (d.effortCost (v0 v1)))))) ∧ ((d.normalized d.discount d.volatility x.badEffort (fun v1 : p.History => ((d.thetaBad * (d.utility (x.badWage v1))) - (d.effortCost (x.badEffort v1))))) ≥ (d.normalized d.discount d.volatility v0 (fun v1 : p.History => ((d.thetaBad * (d.utility (x.goodWage v1))) - (d.effortCost (v0 v1)))))))) ∧ ((¬ x.hireBoth) → ((d.normalized d.discount d.volatility v0 (fun v1 : p.History => ((d.thetaBad * (d.utility (x.goodWage v1))) - (d.effortCost (v0 v1))))) ≤ d.reservation)))))
  observe := fun _ x => x
  value := fun d x =>
    (if x.hireBoth then ((d.probGood * (d.normalized d.discount d.volatility x.goodEffort (fun v0 : p.History => ((x.goodEffort v0) - (x.goodWage v0))))) + (d.probBad * (d.normalized d.discount d.volatility x.badEffort (fun v0 : p.History => ((x.badEffort v0) - (x.badWage v0)))))) else (d.normalized d.discount d.volatility x.goodEffort (fun v0 : p.History => ((x.goodEffort v0) - (x.goodWage v0)))))
  sense := .max

end
end WholeReference
