import ModelJudge
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.Algebra.BigOperators.Fin

namespace FleetArrivalScopes
open scoped BigOperators Classical
noncomputable section

/- These are two explicit completions of the printed arrival-index ranges.
Both retain movements reaching their destination after the last reward period.
The rolling convention retains their future arrivals. The horizon convention
drops those arrival coordinates. In both, carry outside the old vector is zero. -/
inductive Scope | throughHorizon | rolling
structure Parameter where
  periods : Nat
  locations : Nat
  types : Nat
  customers : Nat
  window : Nat
abbrev I (p : Parameter) := Fin p.locations
abbrev K (p : Parameter) := Fin p.types
abbrev C (p : Parameter) := Fin p.customers
abbrev Demand (p : Parameter) := I p → I p → C p → Nat
-- State offsets count periods from the current decision date.
abbrev State (p : Parameter) := I p → K p → Fin p.window → Nat
structure Action (p : Parameter) where
  empty : I p → I p → K p → Nat
  loaded : I p → I p → K p → C p → Nat
structure Input (p : Parameter) where
  travel : I p → I p → Nat
  initial : State p
  mass : Nat → Demand p → ℝ
  emptyCost : Nat → I p → I p → K p → ℝ
  profit : Nat → I p → I p → K p → C p → ℝ
structure Plan (p : Parameter) where
  choose : Nat → State p → Demand p → Action p

private def keeping (scope : Scope) (periods t offset : Nat) : Bool :=
  match scope with | .rolling => true | .throughHorizon => decide (t+offset < periods)
private def admissible {p : Parameter} (s : State p) (v : Demand p) (x : Action p) : Prop :=
  (∀ i k, (∑ j, (x.empty i j k + ∑ c, x.loaded i j k c)) =
    if h : 0 < p.window then s i k ⟨0,h⟩ else 0) ∧
  ∀ i j c, (∑ k, x.loaded i j k c) ≤ v i j c
private def next {p : Parameter} (scope : Scope) (d : Input p) (s : State p) (t : Nat)
    (x : Action p) : State p :=
  fun j k offset => if keeping scope p.periods (t+1) offset.val then
    (if h : offset.val+1 < p.window then s j k ⟨offset.val+1,h⟩ else 0) +
    ∑ i, if d.travel i j=offset.val+1 then x.empty i j k + ∑ c, x.loaded i j k c else 0
  else 0
private def reward {p : Parameter} (d : Input p) (t : Nat) (x : Action p) : ℝ :=
  ∑ i, ∑ j, ∑ k, (-d.emptyCost t i j k * (x.empty i j k : ℝ) +
    ∑ c, d.profit t i j k c * (x.loaded i j k c : ℝ))
private def everyHistory {p : Parameter} (scope : Scope) (d : Input p) (a : Plan p) :
    Nat → Nat → State p → Prop
  | 0, _, _ => True
  | n+1, t, s => ∀ v, 0 < d.mass t v →
      let x := a.choose t s v
      admissible s v x ∧ everyHistory scope d a n (t+1) (next scope d s t x)
private def expected {p : Parameter} (scope : Scope) (d : Input p) (a : Plan p) :
    Nat → Nat → State p → ℝ
  | 0, _, _ => 0
  | n+1, t, s => ∑' v : Demand p,
      let x := a.choose t s v
      d.mass t v*(reward d t x+expected scope d a n (t+1) (next scope d s t x))

def model (scope : Scope) (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun d => 0 < p.periods ∧ 0 < p.window ∧
    (∀ i j, 0 < d.travel i j ∧ d.travel i j ≤ p.window) ∧
    (∃ i j, d.travel i j=p.window) ∧
    (∀ i k n, keeping scope p.periods 0 n.val = false → d.initial i k n=0) ∧
    ∀ t, t<p.periods → (∀ v, 0 ≤ d.mass t v) ∧ Summable (d.mass t) ∧ (∑' v, d.mass t v)=1
  feasible := fun d a => everyHistory scope d a p.periods 0 d.initial
  observe := fun _ a => a
  value := fun d a => expected scope d a p.periods 0 d.initial
  sense := .max
end
end FleetArrivalScopes
