import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

structure Parameter where
  sources : Nat
  transship : Nat
  destinations : Nat
  nutrients : Nat
  groups : Nat
  layers : Nat
  width : Fin (layers+1) → Nat
abbrev Source (p : Parameter) := Fin p.sources
abbrev Hub (p : Parameter) := Fin p.transship
abbrev Dest (p : Parameter) := Fin p.destinations
abbrev From (p : Parameter) := Sum (Source p) (Hub p)
abbrev To (p : Parameter) := Sum (Hub p) (Dest p)
abbrev H (p : Parameter) := Fin p.layers
abbrev Level (p : Parameter) := Fin (p.layers+1)
abbrev UnitAt (p : Parameter) (l : Level p) := Fin (p.width l)
abbrev K (p : Parameter) := UnitAt p 0
structure Input (p : Parameter) where
  arc : From p → To p → Bool
  procurement : Source p → K p → ℝ
  transport : From p → To p → K p → ℝ
  purchaseCap : Source p → K p → ℝ
  transportCap : From p → To p → ℝ
  conversion : ℝ
  demand : Dest p → ℝ
  days : Nat
  nutrient : K p → Fin p.nutrients → ℝ
  requirement : Fin p.nutrients → ℝ
  salt : K p
  sugar : K p
  foodLimit : K p → ℝ
  member : Fin p.groups → K p → Bool
  minGroup : Fin p.groups → ℝ
  maxGroup : Fin p.groups → ℝ
  threshold : ℝ
  weight : (l : H p) → UnitAt p l.succ → UnitAt p l.castSucc → ℝ
  bias : (l : H p) → UnitAt p l.succ → ℝ
  low : (l : H p) → UnitAt p l.succ → ℝ
  high : (l : H p) → UnitAt p l.succ → ℝ
  outputWeight : UnitAt p (Fin.last p.layers) → ℝ
  outputBias : ℝ
structure Plan (p : Parameter) where
  food : K p → ℝ
  flow : From p → To p → K p → ℝ
  score : ℝ
  activation : (l : Level p) → UnitAt p l → ℝ
  preactivation : (l : H p) → UnitAt p l.succ → ℝ
  active : (l : H p) → UnitAt p l.succ → Bool
abbrev Value (_ : Parameter) := ℝ
private def bit (b : Bool) : ℝ := if b then 1 else 0
private def inDomain {p : Parameter} (d : Input p) (f : K p → ℝ) : Prop :=
  (∀ k, 0 ≤ f k ∧ f k ≤ d.foodLimit k) ∧ ∀ g,
   d.minGroup g ≤ (∑ k, if d.member g k then f k else 0) ∧ (∑ k, if d.member g k then f k else 0) ≤ d.maxGroup g
private def pre {p : Parameter} (d : Input p) (l : H p) (r : UnitAt p l.succ)
    (previous : UnitAt p l.castSucc → ℝ) : ℝ :=
  (∑ q, d.weight l r q * previous q) + d.bias l r

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => d.salt ≠ d.sugar ∧ (∀ l r, d.low l r ≤ d.high l r) ∧
    (∀ a : (l : Level p) → UnitAt p l → ℝ, inDomain d (a 0) →
      (∀ (l : H p) r, a l.succ r = max (pre d l r (a l.castSucc)) 0) →
      ∀ (l : H p) r, d.low l r ≤ pre d l r (a l.castSucc) ∧ pre d l r (a l.castSucc) ≤ d.high l r)
  feasible := fun d x =>
    (∀ i j k, 0 ≤ x.flow i j k ∧ (d.arc i j = false → x.flow i j k = 0)) ∧
    (∀ i k, (∑ j, x.flow (.inr i) j k) = ∑ j, x.flow j (.inl i) k) ∧
    (∀ i k, (∑ j, d.conversion * x.flow j (.inr i) k) = d.demand i * x.food k * d.days) ∧
    (∀ i k, (∑ j, x.flow (.inl i) j k) ≤ d.purchaseCap i k) ∧
    (∀ i j, d.arc i j = true → (∑ k, x.flow i j k) ≤ d.transportCap i j) ∧
    (∀ l, d.requirement l ≤ ∑ k, d.nutrient k l * x.food k) ∧
    x.food d.salt = 5 ∧ x.food d.sugar = 20 ∧ inDomain d x.food ∧ d.threshold ≤ x.score ∧
    (∀ k, x.activation 0 k = x.food k) ∧
    (∀ l r, x.preactivation l r = pre d l r (x.activation l.castSucc) ∧
      x.preactivation l r ≤ x.activation l.succ r ∧ 0 ≤ x.activation l.succ r ∧
      x.activation l.succ r ≤ x.preactivation l r - d.low l r * (1-bit (x.active l r)) ∧
      x.activation l.succ r ≤ d.high l r * bit (x.active l r)) ∧
    x.score = (∑ q, d.outputWeight q * x.activation (Fin.last _) q) + d.outputBias
  observe := fun _ x => x
  value := fun d x => (∑ i, ∑ j, ∑ k, d.procurement i k * x.flow (.inl i) j k) +
    ∑ i, ∑ j, ∑ k, d.transport i j k * x.flow i j k
  sense := .min
end
end WholeReference
