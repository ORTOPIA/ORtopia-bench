import ModelJudge
import Mathlib.Data.Real.Basic

namespace WholeReference
set_option autoImplicit false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable

-- P0532 · 单位区间上的均匀测度、可测性、单位方形的 Borel 概率测度判据与实积分作为固定公共原语。决策为联合测度的事件质量函数，核对所有 Borel 边际和严格尾事件，按给定分段畸变积分，不加半分位耦合限制。
abbrev Parameter := Unit

structure Input (p : Parameter) where
  borelUnit : ((ℝ → Prop) → Prop)
  uniformMass : ((ℝ → Prop) → ℝ)
  borelProbabilitySquare : (((ℝ → (ℝ → Prop)) → ℝ) → Prop)
  integral : (ℝ → (ℝ → ((ℝ → ℝ) → ℝ)))

structure Plan (p : Parameter) where
  mass : ((ℝ → (ℝ → Prop)) → ℝ)

abbrev Value (_ : Parameter) := ℝ

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun _ =>
    True
  feasible := fun d x =>
    (d.borelProbabilitySquare x.mass) ∧
    ((x.mass (fun v0 : ℝ => (fun v1 : ℝ => (((0 ≤ v0) ∧ (v0 ≤ 1)) ∧ ((0 ≤ v1) ∧ (v1 ≤ 1)))))) = 1) ∧
    (∀ v0 : (ℝ → Prop), ((d.borelUnit v0) → (((x.mass (fun v1 : ℝ => (fun v2 : ℝ => (((0 ≤ v1) ∧ (v1 ≤ 1)) ∧ ((0 ≤ v2) ∧ (v2 ≤ 1)) ∧ (v0 v1))))) = (d.uniformMass v0)) ∧ ((x.mass (fun v1 : ℝ => (fun v2 : ℝ => (((0 ≤ v1) ∧ (v1 ≤ 1)) ∧ ((0 ≤ v2) ∧ (v2 ≤ 1)) ∧ (v0 v2))))) = (d.uniformMass v0)))))
  observe := fun _ x => x
  value := fun d x =>
    (d.integral 0 2 (fun v0 : ℝ => (if ((x.mass (fun v1 : ℝ => (fun v2 : ℝ => (((0 ≤ v1) ∧ (v1 ≤ 1)) ∧ ((0 ≤ v2) ∧ (v2 ≤ 1)) ∧ ((v1 + v2) > v0))))) ≤ ((1 : ℝ) / 2)) then ((2 * (x.mass (fun v1 : ℝ => (fun v2 : ℝ => (((0 ≤ v1) ∧ (v1 ≤ 1)) ∧ ((0 ≤ v2) ∧ (v2 ≤ 1)) ∧ ((v1 + v2) > v0)))))) - (2 * ((x.mass (fun v1 : ℝ => (fun v2 : ℝ => (((0 ≤ v1) ∧ (v1 ≤ 1)) ∧ ((0 ≤ v2) ∧ (v2 ≤ 1)) ∧ ((v1 + v2) > v0))))) ^ (2 : Nat)))) else ((1 - (2 * (x.mass (fun v1 : ℝ => (fun v2 : ℝ => (((0 ≤ v1) ∧ (v1 ≤ 1)) ∧ ((0 ≤ v2) ∧ (v2 ≤ 1)) ∧ ((v1 + v2) > v0))))))) + (2 * ((x.mass (fun v1 : ℝ => (fun v2 : ℝ => (((0 ≤ v1) ∧ (v1 ≤ 1)) ∧ ((0 ≤ v2) ∧ (v2 ≤ 1)) ∧ ((v1 + v2) > v0))))) ^ (2 : Nat)))))))
  sense := .min

end
end WholeReference
