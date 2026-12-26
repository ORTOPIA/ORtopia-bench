import SignedIntegral
import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
set_option autoImplicit false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
open scoped BigOperators

-- P0516 · 策略由报价与目标库存构成。给定未知真实需求曲线、独立同分布的零均值扰动及受控概率核，以补货后的库存截尾销量，历史只用决策及可见销量更新。目标保留未观测的缺货惩罚和期末持有成本。
open MeasureTheory
structure Parameter where
  nPeriod : Nat
  Hist : Type
  Omega : Type
  measurable : MeasurableSpace Omega
instance (p : Parameter) : MeasurableSpace p.Omega := p.measurable

structure Input (p : Parameter) where
  low : ℝ
  high : ℝ
  initial : ℝ
  penalty : ℝ
  holding : ℝ
  curve : (ℝ → ℝ)
  shock : (p.Omega → ((Fin p.nPeriod) → ℝ))
  firstInfo : p.Hist
  advance : (p.Hist → (ℝ → (ℝ → (ℝ → p.Hist))))
  inventory : ((p.Hist → ℝ) → ((p.Hist → ℝ) → (p.Omega → (Nat → ℝ))))
  history : ((p.Hist → ℝ) → ((p.Hist → ℝ) → (p.Omega → (Nat → p.Hist))))
  law : MeasureTheory.Measure p.Omega
def Input.almostSure {p : Parameter} (d : Input p) (_ _ : p.Hist → ℝ) (E : p.Omega → Prop) : Prop :=
  ∀ᵐ ω ∂d.law, E ω
def Input.expect {p : Parameter} (d : Input p) (_ _ : p.Hist → ℝ) (f : p.Omega → ℝ) : EReal :=
  SignedIntegral.integral d.law f

structure Plan (p : Parameter) where
  post : (p.Hist → ℝ)
  target : (p.Hist → ℝ)

abbrev Value (_ : Parameter) := EReal

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d =>
    MeasureTheory.IsProbabilityMeasure d.law ∧ (p.nPeriod > 0) ∧
    (d.low ≥ 0) ∧
    (d.high > d.low)
  feasible := fun d x =>
    SignedIntegral.pos d.law (fun v1 => ∑ v0 : Fin p.nPeriod, ((((x.post (d.history x.post x.target v1 (Fin.val v0))) * (min ((d.curve (x.post (d.history x.post x.target v1 (Fin.val v0)))) + (d.shock v1 v0)) (x.target (d.history x.post x.target v1 (Fin.val v0))))) - (d.penalty * (max (((d.curve (x.post (d.history x.post x.target v1 (Fin.val v0)))) + (d.shock v1 v0)) - (x.target (d.history x.post x.target v1 (Fin.val v0)))) 0))) - (d.holding * (max ((x.target (d.history x.post x.target v1 (Fin.val v0))) - ((d.curve (x.post (d.history x.post x.target v1 (Fin.val v0)))) + (d.shock v1 v0))) 0)))) ≠ ⊤ ∧
    (d.almostSure x.post x.target (fun v0 : p.Omega => (((d.inventory x.post x.target v0 0) = d.initial) ∧ ((d.history x.post x.target v0 0) = d.firstInfo) ∧ (∀ v1 : (Fin p.nPeriod), (((x.post (d.history x.post x.target v0 (Fin.val v1))) ≥ d.low) ∧ ((x.post (d.history x.post x.target v0 (Fin.val v1))) ≤ d.high) ∧ ((x.target (d.history x.post x.target v0 (Fin.val v1))) ≥ (d.inventory x.post x.target v0 (Fin.val v1))) ∧ ((d.inventory x.post x.target v0 ((Fin.val v1) + 1)) = (max ((x.target (d.history x.post x.target v0 (Fin.val v1))) - ((d.curve (x.post (d.history x.post x.target v0 (Fin.val v1)))) + (d.shock v0 v1))) 0)) ∧ ((d.history x.post x.target v0 ((Fin.val v1) + 1)) = (d.advance (d.history x.post x.target v0 (Fin.val v1)) (x.post (d.history x.post x.target v0 (Fin.val v1))) (x.target (d.history x.post x.target v0 (Fin.val v1))) (min ((d.curve (x.post (d.history x.post x.target v0 (Fin.val v1)))) + (d.shock v0 v1)) (x.target (d.history x.post x.target v0 (Fin.val v1)))))))))))
  observe := fun _ x => x
  value := fun d x =>
    SignedIntegral.integral d.law (fun v1 => ∑ v0 : Fin p.nPeriod, ((((x.post (d.history x.post x.target v1 (Fin.val v0))) * (min ((d.curve (x.post (d.history x.post x.target v1 (Fin.val v0)))) + (d.shock v1 v0)) (x.target (d.history x.post x.target v1 (Fin.val v0))))) - (d.penalty * (max (((d.curve (x.post (d.history x.post x.target v1 (Fin.val v0)))) + (d.shock v1 v0)) - (x.target (d.history x.post x.target v1 (Fin.val v0)))) 0))) - (d.holding * (max ((x.target (d.history x.post x.target v1 (Fin.val v0))) - ((d.curve (x.post (d.history x.post x.target v1 (Fin.val v0)))) + (d.shock v1 v0))) 0))))
  sense := .max
end
end WholeReference
