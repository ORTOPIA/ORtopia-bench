import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

structure Parameter where
  itineraries : Nat
  routes : Nat
  scenarios : Nat
abbrev I (p : Parameter) := Fin p.itineraries
abbrev R (p : Parameter) := Fin p.routes
abbrev S (p : Parameter) := Fin p.scenarios
structure Input (p : Parameter) where
  relevant : S p → I p → Bool
  belongs : S p → I p → R p → Bool
  insertable : S p → I p → R p → Bool
  nonscheduled : S p → R p → Bool
  allRoute : R p → Bool
  arc : S p → R p → R p → Bool
  routeLimit : Nat
  probability : S p → ℝ
  chooseCost : I p → ℝ
  baseCost : ℝ
  runCost : R p → ℝ
  adjustment : S p → I p → R p → ℝ
  insertCost : S p → I p → R p → ℝ
  linkCost : S p → R p → R p → ℝ
structure Plan (p : Parameter) where
  chosen : I p → Bool
  direct : S p → I p → R p → Bool
  inserted : S p → I p → R p → Bool
  removed : S p → I p → R p → Bool
  linked : S p → R p → R p → Bool
abbrev Value (_ : Parameter) := ℝ
private def bit (b : Bool) : ℝ := if b then 1 else 0
private def canUse {p : Parameter} (d : Input p) (s : S p) (i : I p) (r : R p) : Bool :=
  d.relevant s i && d.belongs s i r
private def canInsert {p : Parameter} (d : Input p) (s : S p) (i : I p) (r : R p) : Bool :=
  d.relevant s i && d.insertable s i r
private def anyUse {p : Parameter} (d : Input p) (s : S p) (r : R p) : Bool :=
  decide (∃ i, canUse d s i r = true)
private def anyInsert {p : Parameter} (d : Input p) (s : S p) (r : R p) : Bool :=
  decide (∃ i, canInsert d s i r = true)
private def canRemove {p : Parameter} (d : Input p) (s : S p) (i : I p) (r : R p) : Bool :=
  anyInsert d s r && canUse d s i r && !d.nonscheduled s r

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => (∀ s, 0 ≤ d.probability s) ∧ (∑ s, d.probability s) = 1
  feasible := fun d x =>
    (∀ s i r, (x.direct s i r = true → canUse d s i r = true) ∧
      (x.inserted s i r = true → canInsert d s i r = true) ∧
      (x.removed s i r = true → canRemove d s i r = true)) ∧
    (∀ s r t, x.linked s r t = true → d.arc s r t = true) ∧
    (∑ i, bit (x.chosen i)) ≤ (d.routeLimit : ℝ) ∧
    (∀ r, d.allRoute r = true → (∑ i, if ∃ s, d.belongs s i r = true then bit (x.chosen i) else 0) = 1) ∧
    (∀ s r, d.nonscheduled s r = true → (∑ i, bit (x.inserted s i r)) + (∑ i, bit (x.direct s i r)) = 1) ∧
    (∀ s r, anyInsert d s r = true → d.nonscheduled s r = false →
      (∑ i, bit (x.inserted s i r)) = ∑ i, bit (x.removed s i r)) ∧
    (∀ s r, anyUse d s r = true →
      (∑ t, if anyUse d s t then bit (x.linked s r t) else 0) ≤ (∑ i, bit (x.direct s i r)) ∧
      (∑ t, if anyUse d s t then bit (x.linked s t r) else 0) ≤ (∑ i, bit (x.direct s i r))) ∧
    (∀ s i, d.relevant s i = true → (∑ r, ((if d.nonscheduled s r then 0 else bit (x.direct s i r)) +
      bit (x.inserted s i r) + bit (x.removed s i r))) ≤ bit (x.chosen i))
  observe := fun _ x => x
  value := fun d x => (∑ i, d.chooseCost i * bit (x.chosen i)) + ∑ s, d.probability s *
    ((∑ i, ∑ r, ((d.baseCost + d.runCost r) * bit (x.direct s i r) -
      (if d.nonscheduled s r then 0 else d.adjustment s i r * bit (x.direct s i r)) +
      d.insertCost s i r * bit (x.inserted s i r) - d.adjustment s i r * bit (x.removed s i r))) +
      ∑ r, ∑ t, (d.linkCost s r t - d.baseCost) * bit (x.linked s r t))
  sense := .min
end
end WholeReference
