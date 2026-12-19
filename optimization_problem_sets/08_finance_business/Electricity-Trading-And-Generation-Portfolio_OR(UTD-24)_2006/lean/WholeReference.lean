import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  extraPeriods : Nat
  extraSegments : Fin (extraPeriods+1) → Nat
  generators : Nat
  days : Nat

abbrev Period (p : Parameter) := Fin (p.extraPeriods+1)
abbrev Segment (p : Parameter) (t : Period p) := Fin (p.extraSegments t+1)
abbrev Gen (p : Parameter) := Fin p.generators
abbrev SegmentData (p : Parameter) (α : Type) := (t : Period p) → Segment p t → α
abbrev Position := Fin 2  -- long, short
abbrev Peak := Fin 2      -- on-peak, off-peak
structure Input (p : Parameter) where
  peak : Nat → Peak
  dayPeriod : Fin p.days → Period p
  daySegments : (k : Fin p.days) → Finset (Segment p (dayPeriod k))
  regulatedPrice : ℝ
  liquidity : ℝ
  demand : SegmentData p ℝ
  spotPrice : SegmentData p ℝ
  forwardPrice : Period p → Period p → Peak → ℝ
  gasPrice : Period p → Period p → ℝ
  profitFloor : Period p → ℝ
  maxLoss : ℝ
  coalPrice : Period p → ℝ
  nuclearPrice : Period p → ℝ
  gas : Finset (Gen p)
  coal : Finset (Gen p)
  nuclear : Finset (Gen p)
  minGeneration : Gen p → ℝ
  maxGeneration : Gen p → ℝ
  upTime : Gen p → ℤ
  downTime : Gen p → ℤ
  intercept : Gen p → ℝ
  slope : Gen p → ℝ
  scheduled : Gen p → SegmentData p Bool
  available : Gen p → SegmentData p Bool
  initialHolding : Period p → Peak → Position → ℝ
  initialGas : Period p → ℝ
  initialCommit : Gen p → Period p → Bool
  tradeLimit : Period p → Period p → Peak → Position → ℝ
  holdingLimit : Period p → Period p → Peak → Position → ℝ

structure Plan (p : Parameter) where
  trade : Period p → Period p → Peak → Position → ℝ
  gasTrade : Period p → Period p → ℝ
  spot : SegmentData p ℝ
  power : Gen p → SegmentData p ℝ
  commit : Gen p → SegmentData p Bool

abbrev Value (_ : Parameter) := ℝ
def hours (e : Peak) : ℝ := if e = 0 then 16 else 8
def bit (b : Bool) : ℝ := if b then 1 else 0

def priorHolding {p : Parameter} (d : Input p) (x : Plan p) (a t : Period p) (e : Peak) (s : Position) :=
  d.initialHolding t e s + ∑ j, if j < a then x.trade j t e s else 0
def holding {p : Parameter} (d : Input p) (x : Plan p) (a t : Period p) (e : Peak) (s : Position) :=
  priorHolding d x a t e s + x.trade a t e s
def electricityCost {p : Parameter} (d : Input p) (x : Plan p) (t : Period p) : ℝ :=
  (p.extraSegments t+1 : ℝ)/2 * ∑ e, ∑ a, if a ≤ t then
    d.forwardPrice a t e * (x.trade a t e 0 - x.trade a t e 1) * hours e else 0
def gasCost {p : Parameter} (d : Input p) (x : Plan p) (t : Period p) : ℝ :=
  ∑ a, if a ≤ t then d.gasPrice a t * x.gasTrade a t else 0
def fuelUse {p : Parameter} (d : Input p) (x : Plan p) (fuel : Finset (Gen p)) (t : Period p) (j : Segment p t) : ℝ :=
  ∑ i ∈ fuel, (d.intercept i + d.slope i * x.power i t j)
def segmentProfit {p : Parameter} (d : Input p) (x : Plan p) (t : Period p) (j : Segment p t) : ℝ :=
  (d.demand t j * d.regulatedPrice - x.spot t j * d.spotPrice t j) * hours (d.peak j.val) -
    (gasCost d x t / (p.extraSegments t+1 : ℝ) + d.nuclearPrice t * fuelUse d x d.nuclear t j +
      d.coalPrice t * fuelUse d x d.coal t j)
def periodProfit {p : Parameter} (d : Input p) (x : Plan p) (t : Period p) : ℝ :=
  (∑ j, segmentProfit d x t j) - electricityCost d x t

def legal {p : Parameter} (d : Input p) : Prop :=
  (∀ k, (d.daySegments k).card = 2) ∧ (∀ t e s, 0 ≤ d.initialHolding t e s) ∧
  (∀ t, 0 ≤ d.initialGas t) ∧ (∀ a t e s, a ≤ t → 0 ≤ d.tradeLimit a t e s ∧ 0 ≤ d.holdingLimit a t e s)

def feasible {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ a t, if a ≤ t then 0 ≤ x.gasTrade a t ∧ ∀ e s, 0 ≤ x.trade a t e s ∧
    x.trade a t e s ≤ d.tradeLimit a t e s ∧ holding d x a t e s ≤ d.holdingLimit a t e s
    else x.gasTrade a t = 0 ∧ ∀ e s, x.trade a t e s = 0) ∧
  (∀ a e s, (∑ t, if a ≤ t then x.trade a t e s else 0) ≤
    d.liquidity * ∑ t, if a ≤ t then priorHolding d x a t e s else 0) ∧
  (∀ t, d.profitFloor t ≤ periodProfit d x t ∧
    d.initialGas t + (∑ a, x.gasTrade a t) = ∑ j, fuelUse d x d.gas t j) ∧
  (∀ t (j : Segment p t),
    let e := d.peak j.val
    holding d x t t e 0 - holding d x t t e 1 + x.spot t j +
      (∑ i, x.power i t j) = d.demand t j) ∧
  (∀ i t (j : Segment p t),
    let active := bit (x.commit i t j)
    let prev := if j.val = 0 then bit (d.initialCommit i t) else
      bit (x.commit i t ⟨j.val-1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩)
    d.minGeneration i * active ≤ x.power i t j ∧ x.power i t j ≤ d.maxGeneration i * active ∧
    active ≤ bit (d.scheduled i t j) ∧ active ≤ bit (d.available i t j) ∧
    ∀ k : Segment p t, j < k →
      (((k.val : ℤ) < j.val + d.upTime i) → active-prev ≤ bit (x.commit i t k)) ∧
      (((k.val : ℤ) < j.val + d.downTime i) → prev-active ≤ 1-bit (x.commit i t k))) ∧
  (∀ k, let t := d.dayPeriod k
        0 ≤ (∑ j ∈ d.daySegments k, segmentProfit d x t j) -
          2/(p.extraSegments t+1 : ℝ)*electricityCost d x t + d.maxLoss)

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := legal
  feasible := feasible
  observe := fun _ x => x
  value := fun d x => ∑ t, periodProfit d x t
  sense := .max

end
end WholeReference
