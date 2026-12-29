import ModelJudge
import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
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
  -- Public constants common to all stores and all periods.
  demandLow : ℝ
  demandHigh : ℝ
  densityLow : ℝ
  densityHigh : ℝ
  -- The evaluation law, never an extra argument of the decision rule.
  density : Fin p.nStore → ℝ → ℝ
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

open MeasureTheory

def withinBounds (l u a b : ℝ) : Prop :=
  0 < l ∧ l < u ∧ 0 < a ∧ a ≤ b ∧ a * (u - l) ≤ 1 ∧ 1 ≤ b * (u - l)

-- The same set of admissible laws is used for all policies.
def allowedDensity (l u a b : ℝ) (f : ℝ → ℝ) : Prop :=
  IntegrableOn f (Set.Icc l u) ∧
  (∀ z ∈ Set.Icc l u, a ≤ f z ∧ f z ≤ b) ∧
  (∫ z in Set.Icc l u, f z) = 1

def storeCDF {p : Parameter} (d : Input p) (i : Fin p.nStore) (z : ℝ) :=
  ∫ x in Set.Icc d.demandLow (min z d.demandHigh), d.density i x

-- Link the complete finite joint CDF to the given expectation operator.
-- A product over all store-period pairs expresses independence.
def boundedDemand {p : Parameter} (d : Input p) : Prop :=
  withinBounds d.demandLow d.demandHigh d.densityLow d.densityHigh ∧
  (∀ i, allowedDensity d.demandLow d.demandHigh d.densityLow d.densityHigh (d.density i)) ∧
  ∀ (ship : p.Hist → Fin p.nStore → ℝ),
    d.almostSure ship (fun ω => ∀ t i, d.demandLow ≤ d.demand ω t i ∧
                                         d.demand ω t i ≤ d.demandHigh) ∧
    ∀ z : Fin p.nPeriod → Fin p.nStore → ℝ,
      d.expect ship (fun ω => if ∀ t i, d.demand ω t i ≤ z t i then 1 else 0) =
        ∏ t, ∏ i, storeCDF d i (z t i)

structure Plan (p : Parameter) where
  ship : (p.Hist → ((Fin p.nStore) → ℝ))

abbrev Value (_ : Parameter) := ℝ

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d =>
    boundedDemand d ∧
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
