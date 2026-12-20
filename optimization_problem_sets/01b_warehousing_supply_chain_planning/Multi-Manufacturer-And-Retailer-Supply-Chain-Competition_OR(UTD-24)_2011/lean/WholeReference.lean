import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  manufacturers : Nat
  retailers : Nat
  products : Nat
abbrev Maker (p : Parameter) := Fin p.manufacturers
abbrev Store (p : Parameter) := Fin p.retailers
abbrev Product (p : Parameter) := Fin p.products
abbrev Retail (p : Parameter) := Store p → Product p → ℝ
structure Input (p : Parameter) where
  cost : Maker p → Product p → ℝ
  intercept : Retail p
  sensitivity : Store p → Product p → Store p → Product p → ℝ
  risk : Store p → ℝ
  sigma : ℝ
structure Plan (p : Parameter) where
  production : Maker p → Product p → ℝ
  orders : Retail p
  wholesale : Product p → ℝ
abbrev Value (p : Parameter) := Maker p → ℝ

-- Source (12) uses twice the diagonal retailer block, including asymmetric H_j.
def matrix {p : Parameter} (d : Input p) (z : Retail p) (j : Store p) (g : Product p) : ℝ :=
  ∑ r, ∑ h, (if r=j then 2 else 1)*d.sensitivity j g r h*z r h
def feasibleBlock {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ i g, 0 ≤ x.production i g) ∧ (∀ g, (∑ i, x.production i g) = ∑ j, x.orders j g) ∧
  ∀ j g, let slack := x.wholesale g/(1-d.risk j*d.sigma)-d.intercept j g+matrix d x.orders j g
         0 ≤ slack ∧ 0 ≤ x.orders j g ∧ x.orders j g*slack=0
def profit {p : Parameter} (d : Input p) (x : Plan p) (i : Maker p) :=
  ∑ g, (x.wholesale g-d.cost i g)*x.production i g

-- A joint equilibrium is a feasible point that admits no profitable unilateral
-- MPEC deviation. Wholesale prices and retailer responses may change in a deviation.
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => 0 < p.manufacturers ∧ 0 < p.retailers ∧ 0 < p.products ∧
    0 ≤ d.sigma ∧ (∀ j, 0 ≤ d.risk j ∧ 0 < 1-d.risk j*d.sigma) ∧
    ∀ z : Retail p, (∃ j g, z j g ≠ 0) → 0 < ∑ j, ∑ g, z j g*matrix d z j g
  feasible := fun d x => feasibleBlock d x ∧ ∀ i y, feasibleBlock d y →
    (∀ k, k ≠ i → ∀ g, x.production k g=y.production k g) → profit d y i ≤ profit d x i
  observe := fun _ x => x
  value := fun d x => profit d x
  sense := .max

end
end WholeReference
