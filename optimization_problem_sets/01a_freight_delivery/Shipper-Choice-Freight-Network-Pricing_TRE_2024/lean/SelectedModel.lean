import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace SelectedFreight
open scoped BigOperators
set_option autoImplicit false
noncomputable section

-- Executable reading of (19)–(35): N includes zero, bit domains are local,
-- competitor indicators range over every h, and βc is nonzero.
structure Parameter where
  terminals : Nat
  pairs : Nat
  services : Nat
  vehicles : Nat
  alternatives : Nat
  legs : Fin services → Nat
  bits : Fin services → Fin vehicles → Nat
abbrev N (p : Parameter) := Fin p.terminals
abbrev A (p : Parameter) := Fin p.pairs
abbrev S (p : Parameter) := Fin p.services
abbrev K (p : Parameter) := Fin p.vehicles
abbrev H (p : Parameter) := Fin p.alternatives
abbrev L (p : Parameter) (s : S p) := Fin (p.legs s)
abbrev Digit (p : Parameter) (s : S p) (k : K p) := Fin (p.bits s k)
structure Input (p : Parameter) where
  origin : A p → N p
  dest : A p → N p
  leg : (s : S p) → L p s → A p
  uses : (s : S p) → A p → L p s → Bool
  maxTime : ℝ
  sail : S p → K p → ℝ
  port : S p → K p → ℝ
  available : K p → Nat
  capacity : K p → ℝ
  demand : A p → ℝ
  fixed : S p → K p → ℝ
  variableCost : A p → S p → K p → ℝ
  operatorUtility : A p → ℝ
  otherUtility : A p → H p → ℝ
  priceCoefficient : ℝ
  frequencyCoefficient : ℝ
  bigM : A p → Option (H p) → Bool → ℝ
structure Plan (p : Parameter) where
  vehicles : S p → K p → Nat
  frequency : S p → K p → Nat
  price : A p → ℝ
  cargo : A p → S p → K p → ℝ
  competitor : A p → H p → ℝ
  frequencyBit : (s : S p) → (k : K p) → Digit p s k → Bool
  product : A p → (s : S p) → (k : K p) → Digit p s k → Nat
  dual : A p → ℝ
  indicator : A p → Option (H p) → Bool → Bool
abbrev Value (_ : Parameter) := ℝ
private def bit (b : Bool) : ℝ := if b then 1 else 0
private def cycles {p : Parameter} (d : Input p) (s : S p) (k : K p) := d.maxTime/(d.sail s k+d.port s k)
private def covers {p : Parameter} (d : Input p) (a : A p) (s : S p) : ℝ :=
  if (∃ l, d.origin (d.leg s l) = d.origin a) ∧ (∃ l, d.origin (d.leg s l) = d.dest a) then 1 else 0
private def operatorCargo {p : Parameter} (x : Plan p) (a : A p) := ∑ s, ∑ k, x.cargo a s k
private def alternative {p : Parameter} (d : Input p) (x : Plan p) (a : A p) (h : Option (H p)) : Prop :=
  let utility := match h with
    | some j => d.otherUtility a j
    | none => d.operatorUtility a + d.priceCoefficient*x.price a +
              d.frequencyCoefficient*(∑ s, ∑ k, covers d a s*(x.frequency s k : ℝ))
  let quantity := match h with
    | some j => x.competitor a j
    | none => operatorCargo x a
  let indicatorI := bit (x.indicator a h false); let indicatorII := bit (x.indicator a h true)
  x.dual a ≤ -utility ∧ -utility-x.dual a ≤ d.bigM a h false*indicatorI ∧
    quantity ≤ d.bigM a h true*indicatorII ∧ indicatorI+indicatorII ≤ 1

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => d.priceCoefficient ≠ 0 ∧ (∀ a, d.origin a ≠ d.dest a ∧ 0 ≤ d.demand a) ∧
    (∀ i j : N p, i ≠ j → ∃! a, d.origin a = i ∧ d.dest a = j) ∧
    (∀ s, 0 < p.legs s ∧ (∀ l l' : L p s,
        (l.val+1) % p.legs s = l'.val → d.dest (d.leg s l) = d.origin (d.leg s l')) ∧
      ∀ k, let n := p.bits s k; let bound := cycles d s k*(d.available k : ℝ)+1
           0 < d.sail s k+d.port s k ∧ bound ≤ (2:ℝ)^n ∧ (n = 0 ∨ (2:ℝ)^(n-1) < bound))
  feasible := fun d x =>
    (∀ k, (∑ s, x.vehicles s k) ≤ d.available k) ∧
    (∀ s k, (x.frequency s k : ℝ) ≤ cycles d s k*(x.vehicles s k : ℝ) ∧ x.frequency s k ≤ 35 ∧
      (x.frequency s k : ℝ) = (∑ b : Digit p s k, (2:ℝ)^b.val*bit (x.frequencyBit s k b)) ∧
      ∀ l : L p s, (∑ a, bit (d.uses s a l)*x.cargo a s k) ≤ d.capacity k*(x.frequency s k : ℝ)) ∧
    (∀ a, 0 ≤ x.price a ∧ 0 ≤ x.dual a ∧ (∀ h, 0 ≤ x.competitor a h) ∧
      operatorCargo x a + (∑ h, x.competitor a h) = d.demand a ∧ (∀ h, alternative d x a h) ∧
      ∀ s k, 0 ≤ x.cargo a s k ∧ x.cargo a s k ≤ (∑ l, bit (d.uses s a l)*d.demand a) ∧
        ∀ b, let f := bit (x.frequencyBit s k b); let y := (x.product a s k b : ℝ)
             y ≤ d.demand a*f ∧ y ≤ x.cargo a s k ∧ x.cargo a s k-d.demand a*(1-f) ≤ y)
  observe := fun _ x => x
  value := fun d x => (∑ a, (-1/d.priceCoefficient)*(d.demand a*x.dual a +
    (∑ h, d.otherUtility a h*x.competitor a h) + d.operatorUtility a*operatorCargo x a +
    d.frequencyCoefficient*(∑ s, ∑ k, covers d a s*(∑ b : Digit p s k, (2:ℝ)^b.val*(x.product a s k b : ℝ))))) -
    (∑ s, ∑ k, d.fixed s k*(x.frequency s k : ℝ)) - ∑ a, ∑ s, ∑ k, d.variableCost a s k*x.cargo a s k
  sense := .max
end
end SelectedFreight
