import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

structure Parameter where
  nodes : Nat
  hubs : Nat
  core : Nat
  latent : Nat
  attractive : Fin latent → Nat
  referenceOnly : Fin latent → Nat
abbrev N (p : Parameter) := Fin p.nodes
abbrev H (p : Parameter) := Fin p.hubs
abbrev L (p : Parameter) := Fin p.latent
abbrev Trip (p : Parameter) := Sum (Fin p.core) (L p)
abbrev Path {p : Parameter} (r : L p) := Sum (Fin (p.attractive r)) (Fin (p.referenceOnly r))
structure Input (p : Parameter) where
  hubNode : H p → N p
  origin : Trip p → N p
  dest : Trip p → N p
  fixed : H p → H p → Bool
  openingCost : H p → H p → ℝ
  hubCost : Trip p → H p → H p → ℝ
  arcCost : Trip p → N p → N p → ℝ
  weight : Trip p → ℝ
  pathHub : (r : L p) → Path r → H p → H p → Bool
  pathCost : (r : L p) → Path r → ℝ
  bigM : (r : L p) → Path r → ℝ
  fare : ℝ
  -- Independent directed membership tables. All true recovers the paper's
  -- full Cartesian index sets, including their diagonal entries.
  hubAllowed : H p → H p → Bool
  arcAllowed : N p → N p → Bool
structure Plan (p : Parameter) where
  opened : H p → H p → Bool
  hubUsed : Trip p → H p → H p → Bool
  arcUsed : Trip p → N p → N p → Bool
  cost : Trip p → ℝ
  available : (r : L p) → Path r → Bool
  counted : (r : L p) → Fin (p.attractive r) → Bool
abbrev Value (_ : Parameter) := ℝ
private def bit (b : Bool) : ℝ := if b then 1 else 0

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d =>
    Function.Injective d.hubNode ∧
    (∀ h k, d.fixed h k = true → d.hubAllowed h k = true) ∧
    (∀ r a h k, d.pathHub r a h k = true → d.hubAllowed h k = true)
  feasible := fun d x =>
    -- Keep dense plan coordinates with a unique zero extension on missing arcs.
    -- hubUsed is already bounded by opened below. Optional links need not open.
    (∀ h k, x.opened h k = true → d.hubAllowed h k = true) ∧
    (∀ r i j, x.arcUsed r i j = true → d.arcAllowed i j = true) ∧
    (∀ h, (∑ k, bit (x.opened h k)) = ∑ k, bit (x.opened k h)) ∧
    (∀ h k, d.fixed h k = true → x.opened h k = true) ∧
    (∀ r, x.cost r = (∑ h, ∑ k, d.hubCost r h k * bit (x.hubUsed r h k)) +
      ∑ i, ∑ j, d.arcCost r i j * bit (x.arcUsed r i j)) ∧
    (∀ r i, (∑ h, if d.hubNode h = i then
        ∑ k, (bit (x.hubUsed r h k) - bit (x.hubUsed r k h)) else 0) +
      (∑ j, (bit (x.arcUsed r i j) - bit (x.arcUsed r j i))) =
      (if i = d.origin r then 1 else if i = d.dest r then -1 else 0)) ∧
    (∀ r h k, bit (x.hubUsed r h k) ≤ bit (x.opened h k)) ∧
    (∀ r a, (x.available r a = true ↔
       ∀ h k, d.pathHub r a h k = true → x.opened h k = true)) ∧
    (∀ r a, x.cost (.inr r) ≤ d.pathCost r a + d.bigM r a * (1 - bit (x.available r a))) ∧
    (∀ r a, bit (x.counted r a) ≤ bit (x.available r (.inl a))) ∧
    (∀ r a h k, d.pathHub r (.inl a) h k = false →
       bit (x.counted r a) ≤ 1 - bit (x.hubUsed (.inr r) h k)) ∧
    (∀ r a, bit (x.counted r a) ≥
      (∑ h, ∑ k, if d.pathHub r (.inl a) h k then bit (x.hubUsed (.inr r) h k) - 1
        else -bit (x.hubUsed (.inr r) h k)) + 1) ∧
    (∀ r, 0 ≤ x.cost r)
  observe := fun _ x => x
  value := fun d x =>
    (∑ h, ∑ k, d.openingCost h k * bit (x.opened h k)) +
    (∑ r : Fin p.core, d.weight (.inl r) * x.cost (.inl r)) +
    ∑ r : L p, ∑ a : Fin (p.attractive r),
      d.weight (.inr r) * bit (x.counted r a) * (d.pathCost r (.inl a) - d.fare)
  sense := .min
end
end WholeReference
