import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

structure Parameter where
  products : Nat
  facilities : Nat
  distributions : Fin products → Nat
  scenarios : (i : Fin products) → Fin (distributions i) → Nat
  levels : Fin products → Fin facilities → Nat
abbrev I (p : Parameter) := Fin p.products
abbrev F (p : Parameter) := Fin p.facilities
abbrev D {p : Parameter} (i : I p) := Fin (p.distributions i)
abbrev S {p : Parameter} (i : I p) (j : D i) := Fin (p.scenarios i j)
abbrev L {p : Parameter} (i : I p) (f : F p) := Fin (p.levels i f)
structure Input (p : Parameter) where
  unitCost : I p → F p → ℝ
  capacity : F p → ℝ
  facilityBound : F p → ℝ
  lower : (i : I p) → (f : F p) → L i f → ℝ
  upper : (i : I p) → (f : F p) → L i f → ℝ
  required : (i : I p) → (f : F p) → D i → L i f
  probability : (i : I p) → (j : D i) → S i j → ℝ
  yieldRate : (i : I p) → F p → (j : D i) → S i j → ℝ
  demand : (i : I p) → (j : D i) → S i j → ℝ
  discountedBound : (i : I p) → (j : D i) → S i j → ℝ
  fullPrice : I p → ℝ
  discountPrice : I p → ℝ
structure Plan (p : Parameter) where
  production : I p → F p → ℝ
  level : (i : I p) → (f : F p) → L i f → Bool
  distribution : (i : I p) → D i → Bool
  inventory : (i : I p) → (j : D i) → S i j → ℝ
  full : (i : I p) → (j : D i) → S i j → ℝ
  discounted : (i : I p) → (j : D i) → S i j → ℝ
  paidFull : (i : I p) → (j : D i) → S i j → ℝ
  paidDiscount : (i : I p) → (j : D i) → S i j → ℝ
abbrev Value (_ : Parameter) := ℝ
private def bit (b : Bool) : ℝ := if b then 1 else 0
private def physical {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ f, (∑ i, x.production i f) ≤ d.capacity f) ∧
  (∀ i f, (∑ l, bit (x.level i f l)) = 1 ∧ 0 ≤ x.production i f ∧
    (∑ l, d.lower i f l * bit (x.level i f l)) ≤ x.production i f ∧
    x.production i f ≤ ∑ l, min (d.facilityBound f) (d.upper i f l) * bit (x.level i f l)) ∧
  (∀ i, (∑ j, bit (x.distribution i j)) = 1) ∧
  (∀ i j, (p.facilities : ℝ) * bit (x.distribution i j) ≤ ∑ f, bit (x.level i f (d.required i f j))) ∧
  (∀ i j s, x.inventory i j s = (∑ f, d.yieldRate i f j s * x.production i f) ∧
    x.full i j s ≤ d.demand i j s ∧ x.full i j s + x.discounted i j s = x.inventory i j s ∧
    0 ≤ x.full i j s ∧ 0 ≤ x.discounted i j s ∧ 0 ≤ x.inventory i j s)
private def mc (v sale bound selected : ℝ) : Prop :=
  0 ≤ v ∧ v ≤ sale ∧ v ≤ bound * selected ∧ sale - bound * (1 - selected) ≤ v

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => (∀ i j, (∀ s, 0 ≤ d.probability i j s) ∧ (∑ s, d.probability i j s) = 1) ∧
    (∀ x, physical d x → ∀ i j s, x.discounted i j s ≤ d.discountedBound i j s)
  feasible := fun d x => physical d x ∧ ∀ i j s,
    mc (x.paidFull i j s) (x.full i j s) (d.demand i j s) (bit (x.distribution i j)) ∧
    mc (x.paidDiscount i j s) (x.discounted i j s) (d.discountedBound i j s) (bit (x.distribution i j))
  observe := fun _ x => x
  value := fun d x => -(∑ i, ∑ f, d.unitCost i f * x.production i f) +
    ∑ i, ∑ j, ∑ s, d.probability i j s * (d.fullPrice i * x.paidFull i j s +
      d.discountPrice i * x.paidDiscount i j s)
  sense := .max
end
end WholeReference
