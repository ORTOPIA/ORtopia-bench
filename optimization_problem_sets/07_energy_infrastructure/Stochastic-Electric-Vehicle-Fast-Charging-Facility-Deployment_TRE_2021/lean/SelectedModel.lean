import ModelJudge
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Fin
namespace ChargerRing
noncomputable section
open scoped BigOperators
structure Parameter where
  n : Nat
  ringSize : 3 ≤ n
abbrev Site (p : Parameter) := Fin p.n
structure Input (p : Parameter) where
  next : Site p ≃ Site p
  next_eq : ∀ i, (next i).val = (i.val + 1) % p.n
  length : Site p → ℝ
  ev : Site p → ℝ
  gas : Site p → ℝ
  mu : Site p → ℝ
  free : Site p → ℝ
  roadCapacity : Site p → ℝ
  center : Site p → ℝ
  siteCost : Site p → ℝ
  chargerCost : Site p → ℝ
  rangeUpper : ℝ
  alpha : ℝ
  flowLimit : ℝ
  valueTime : ℝ
  coCost : ℝ
  positive : 0 < rangeUpper ∧ 0 < alpha ∧ alpha ≤ 1
  siteData : ∀ i, 0 < length i ∧ 0 < free i ∧ 0 < roadCapacity i
  demand : ∀ j, 0 < ev j ∧ ev j ≤ flowLimit ∧ 0 < gas j ∧ gas j ≤ flowLimit ∧ ev j < mu (next j)
  riskGap : ∀ j, min 1 (max (length j) (length (next j)) / rangeUpper) < alpha ∧
    alpha < min 1 ((length j + length (next j)) / rangeUpper)
structure Plan (p : Parameter) where
  built : Site p → Bool
  chargers : Site p → Nat
  evFlow : Site p → ℝ
  gasFlow : Site p → ℝ
def depletion {p} (d : Input p) (x : Plan p) (j : Site p) : ℝ :=
  min 1 ((if x.built (d.next j) then max (d.length j) (d.length (d.next j))
    else d.length j + d.length (d.next j)) / d.rangeUpper)
def feasible {p} (d : Input p) (x : Plan p) : Prop := ∀ j,
  x.evFlow j = d.ev j ∧ x.gasFlow j = d.gas j ∧
  (x.built j = true ↔ 0 < x.chargers j) ∧ x.chargers j ≤ 2 ∧ depletion d x j ≤ d.alpha
def arrival {p} (d : Input p) (x : Plan p) (j : Site p) := x.evFlow (d.next.symm j)
def gasoline {p} (d : Input p) (x : Plan p) (j : Site p) := x.gasFlow j + x.gasFlow (d.next.symm j)
def flow {p} (d : Input p) (x : Plan p) (j : Site p) := gasoline d x j + x.evFlow j + arrival d x j
def time {p} (d : Input p) (x : Plan p) (j : Site p) : ℝ :=
  let q := flow d x j
  let κ := 3 * d.free j / (20 * (d.roadCapacity j)^4)
  d.free j + κ*q^4 + 6*κ*(d.center j)^2*q
def waitTime {p} (d : Input p) (x : Plan p) (j : Site p) : ℝ :=
  let rate := arrival d x j
  let μ := d.mu j
  if x.chargers j = 1 then 1/(μ - rate) else 4*μ/(4*μ^2 - rate^2)
def siteTotal {p} (d : Input p) (x : Plan p) (j : Site p) : ℝ :=
  let t := time d x j
  let emission := ((11063927 : ℝ)/1000000)*t*Real.exp (((8493:ℝ)/1000000)*d.length j/t)
  (if x.built j then d.siteCost j else 0) + (x.chargers j : ℝ) * d.chargerCost j +
    d.valueTime * (flow d x j*t + arrival d x j*waitTime d x j) + d.coCost*gasoline d x j*emission
theorem every_station_opens {p} (d : Input p) (x : Plan p) (h : feasible d x) (j : Site p) :
    x.built j = true := by
  have a := (h (d.next.symm j)).2.2.2.2
  have b := (d.riskGap (d.next.symm j)).2
  cases hj : x.built j with
  | false =>
    simp only [depletion, Equiv.apply_symm_apply, hj, Bool.false_eq_true, ↓reduceIte] at a
    simp only [Equiv.apply_symm_apply] at b
    exact (not_lt_of_ge a b).elim
  | true => rfl
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun _ => True
  feasible := feasible
  observe := fun _ x => x
  value := fun d x => ∑ j, siteTotal d x j
  sense := .min
end
end ChargerRing
