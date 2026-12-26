import Bellman
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.Topology.Instances.EReal
namespace WholeReference
open MeasureTheory Filter
open scoped BigOperators Topology
open Classical
noncomputable section
abbrev Parameter := Bellman.Parameter
structure State (p : Parameter) where
  delay : Fin p.nTrip → ℝ
  passengers : Fin p.nTrip → ℝ
  left : Fin p.nSpare → ℝ
  location : Fin p.nSpare → ℝ
abbrev Dispatch (p : Parameter) := Bellman.Plan p
abbrev Plan (p : Parameter) := Nat → State p → Dispatch p
-- Per-dispatch operating data share the same path of exogenous shocks.
-- Passenger intervals begin at every unit step, including non-dispatch steps.
structure Input (p : Parameter) where
  ms : MeasurableSpace p.Shock
  law : @Measure p.Shock ms
  initial : State p
  delta : Nat
  length : ℝ
  speed : ℝ
  alight : ℝ
  rate : ℝ
  scheduled : Nat → Fin p.nTrip → ℝ
  reached : Nat → State p → p.Shock → Fin p.nTrip → ℝ
  occupancy : Nat → State p → p.Shock → Fin p.nTrip → ℝ
  countAfter : Nat → State p → p.Shock → Fin p.nTrip → ℝ
  deadhead : ℝ → ℝ → ℝ
  activeIntegral : Nat → (Nat → State p) → (Nat → Dispatch p) → p.Shock → Fin p.nTrip → ℝ
  retiredIntegral : Nat → State p → p.Shock → Fin p.nSpare → Fin p.nTrip → ℝ
abbrev Value (_ : Parameter) := Option EReal
variable {p : Parameter}
def travel (d : Input p) (t : Nat) (s : State p) (m : Fin p.nSpare) (i : Fin p.nTrip) :=
  d.deadhead (s.location m) (d.scheduled (t+d.delta) i) / d.speed
def duration (d : Input p) (t : Nat) (s : State p) (ω : p.Shock) (i : Fin p.nTrip) :=
  d.length / (2*d.speed) + d.alight * d.occupancy t s ω i
def eligible (d : Input p) (t : Nat) (s : State p) (a : Dispatch p) :=
  (∀ m, (a.available m = 0 ∨ a.available m = 1) ∧
    -a.available m < s.left m ∧ s.left m ≤ (s.left m + d.delta)*(1-a.available m) ∧
    (∑ i, a.replacement m i) ≤ a.available m) ∧
  (∀ i, (∑ m, a.replacement m i) ≤ 1) ∧
  ∀ m i, (a.replacement m i = 0 ∨ a.replacement m i = 1) ∧
    (a.replacement m i = 1 → travel d t s m i ≤ d.delta)
def advance (d : Input p) (t : Nat) (s : State p) (ω : p.Shock) (a : Dispatch p) : State p where
  delay i := (1-∑ m, a.replacement m i)*(d.scheduled (t+d.delta) i - d.reached t s ω i)
  passengers i := (1-∑ m, a.replacement m i)*d.occupancy t s ω i +
    (∑ m, a.replacement m i)*d.countAfter t s ω i
  left m := (∑ i, a.replacement m i * duration d t s ω i) +
    (1-∑ i, a.replacement m i)*max (s.left m - d.delta) 0
  location m := ∑ i, a.replacement m i*d.reached t s ω i
def trace (d : Input p) (π : Plan p) (ω : p.Shock) : Nat → State p
  | 0 => d.initial
  | n+1 =>
    let s := trace d π ω n
    advance d (n*d.delta) s ω (π (n*d.delta) s)
def pathCost (d : Input p) (π : Plan p) (t : Nat) (ω : p.Shock) : ℝ :=
  let states := trace d π ω
  let actions := fun n => π (n*d.delta) (states n)
  let s := states (t/d.delta)
  let a := actions (t/d.delta)
  ∑ i, (d.activeIntegral t states actions ω i +
    if t % d.delta = 0 then ∑ m, a.replacement m i *
      (d.rate*travel d t s m i + d.rate*duration d t s ω i + d.retiredIntegral t s ω m i)
    else 0)
def valid (d : Input p) : Prop :=
  letI := d.ms
  IsProbabilityMeasure d.law ∧ 0 < p.nTrip ∧ 0 < d.delta ∧ 0 < d.length ∧ 0 < d.speed ∧
    0 ≤ d.rate ∧ 0 ≤ d.alight
def admissible (d : Input p) (π : Plan p) : Prop :=
  letI := d.ms
  ∀ᵐ ω ∂d.law, ∀ n : Nat, let s := trace d π ω n; eligible d (n*d.delta) s (π (n*d.delta) s)
def cost (d : Input p) (π : Plan p) (t : Nat) : Option ℝ :=
  letI := d.ms
  if Integrable (pathCost d π t) d.law then some (∫ ω, pathCost d π t ω ∂d.law) else none
def total (c : Nat → Option ℝ) : Option EReal :=
  if ∀ n, (c n).isSome = true then
    let partials := fun b : Nat => ((∑ n in Finset.range b, (c n).getD 0 : ℝ) : EReal)
    if h : ∃ u, Tendsto partials atTop (𝓝 u) then some (Classical.choose h) else none
  else none
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := valid
  feasible := admissible
  observe := fun _ π => π
  value := fun d π => total (cost d π)
  sense := .min
end
end WholeReference
