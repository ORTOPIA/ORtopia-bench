import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

/- Full scenario-tree form of (1)–(2), using the explicit 2026-11-13 conventions.
The root is nominal. A history stores observed (absolute start time, component)
pairs newest first. No child-policy controls enter its parent's pre-event cost. -/
structure Parameter where
  buses : Nat
  lines : Nat
  batteries : Nat
  generators : Nat
  scenarios : Nat
  periods : Nat
  pieces : Fin batteries → Nat
abbrev N (p : Parameter) := Fin p.buses
abbrev E (p : Parameter) := Fin p.lines
abbrev B (p : Parameter) := Fin p.batteries
abbrev G (p : Parameter) := Fin p.generators
abbrev O (p : Parameter) := Fin p.scenarios
abbrev T (p : Parameter) := Fin p.periods
abbrev History (p : Parameter) := List (Nat × O p)

structure Input (p : Parameter) where
  tail : E p → N p
  head : E p → N p
  atGenerator : G p → N p
  atBattery : B p → N p
  activeDemand : N p → T p → ℝ
  reactiveDemand : N p → T p → ℝ
  resistance : E p → ℝ
  reactance : E p → ℝ
  thermal : E p → ℝ
  minVoltage : N p → ℝ
  maxVoltage : N p → ℝ
  maxActive : G p → ℝ
  minReactive : G p → ℝ
  maxReactive : G p → ℝ
  rampDown : G p → ℝ
  rampUp : G p → ℝ
  energyCapacity : B p → ℝ
  powerCapacity : B p → ℝ
  initialEnergy : B p → ℝ
  slope : (b : B p) → Fin (p.pieces b) → ℝ
  intercept : (b : B p) → Fin (p.pieces b) → ℝ
  step : T p → ℝ
  investCost : B p → ℝ
  penalty : ℝ
  linearCost : G p → ℝ
  quadraticCost : G p → ℝ
  failed : O p → E p ⊕ G p
  recovery : O p → Nat
  waitingMass : T p → ℝ
  scenarioMass : O p → ℝ
  bigM : ℝ

structure Dispatch (p : Parameter) where
  active : G p → ℝ
  reactive : G p → ℝ
  voltage : N p → ℝ
  flowP : E p → ℝ
  flowQ : E p → ℝ
  energy : B p → ℝ
  actualP : B p → ℝ
  actualQ : B p → ℝ
  beforeLoss : B p → ℝ
  shortageP : N p → ℝ
  surplusP : N p → ℝ
  shortageQ : N p → ℝ
  surplusQ : N p → ℝ

structure Policy (p : Parameter) where
  installed : B p → ℝ
  dispatch : History p → Nat → Dispatch p

structure Plan (p : Parameter) where
  installed : B p → ℝ
  dispatch : History p → Nat → Option (Dispatch p)
abbrev Value (_ : Parameter) := ℝ

private def start {p : Parameter} : History p → Nat
  | [] => 1
  | (j,_)::_ => j
private def earliestBase {p : Parameter} (d : Input p) : History p → Nat
  | [] => 1
  | (j,o)::_ => j+d.recovery o

private def eligible {p : Parameter} (d : Input p) : History p → Prop
  | [] => True
  | (j,_)::h => eligible d h ∧ earliestBase d h < j ∧ j ≤ p.periods

private def flag {p : Parameter} (d : Input p) (t : Nat) (component : E p ⊕ G p) :
    History p → ℝ
  | [] => 0
  | (j,o)::_ => if j ≤ t ∧ t ≤ j+d.recovery o ∧ d.failed o = component then 1 else 0

private def net {p : Parameter} (d : Input p) (flow : E p → ℝ) (i : N p) : ℝ :=
  (∑ e, if d.tail e = i then flow e else 0) -
  ∑ e, if d.head e = i then flow e else 0

private def balances {p : Parameter} (d : Input p) (x : Dispatch p) (t : T p) : Prop :=
  ∀ i, (∑ b, if d.atBattery b = i then x.actualP b else 0) +
    (∑ g, if d.atGenerator g = i then x.active g else 0) - d.activeDemand i t +
      x.shortageP i - x.surplusP i = net d x.flowP i ∧
    (∑ b, if d.atBattery b = i then x.actualQ b else 0) +
    (∑ g, if d.atGenerator g = i then x.reactive g else 0) - d.reactiveDemand i t +
      x.shortageQ i - x.surplusQ i = net d x.flowQ i ∧
    d.minVoltage i ≤ x.voltage i ∧ x.voltage i ≤ d.maxVoltage i ∧
    0 ≤ x.shortageP i ∧ 0 ≤ x.surplusP i ∧ 0 ≤ x.shortageQ i ∧ 0 ≤ x.surplusQ i

private def lines {p : Parameter} (d : Input p) (x : Dispatch p) (h : History p) (t : Nat) : Prop :=
  ∀ e, let z := flag d t (.inl e) h
       let drop := -2*(d.resistance e*x.flowP e+d.reactance e*x.flowQ e)
       let diff := x.voltage (d.head e)-x.voltage (d.tail e)
       x.flowP e^2+x.flowQ e^2 ≤ (1-z)*d.thermal e^2 ∧
       drop-z*d.bigM ≤ diff ∧ diff ≤ drop+z*d.bigM

-- At an event's first period the entering generation and storage are taken
-- from its parent at t-1. Subsequent periods consult the same stage.
private def predecessor {p : Parameter} (h : History p) (t : Nat) : History p :=
  if t = start h then h.tail else h

private def generators {p : Parameter} (d : Input p) (x : Policy p) (h : History p) (t : Nat) : Prop :=
  let now := x.dispatch h t
  let prev := x.dispatch (predecessor h t) (t-1)
  ∀ g, let z := flag d t (.inr g) h
       0 ≤ now.active g ∧ now.active g ≤ d.maxActive g*(1-z) ∧
       d.minReactive g*(1-z) ≤ now.reactive g ∧ now.reactive g ≤ d.maxReactive g*(1-z) ∧
       (t > 1 → d.rampDown g-z*d.bigM ≤ now.active g-prev.active g ∧
        now.active g-prev.active g ≤ d.rampUp g+z*d.bigM)

private def batteries {p : Parameter} (d : Input p) (x : Policy p) (h : History p) (t : T p) : Prop :=
  let j := t.val+1
  let now := x.dispatch h j
  ∀ b, let previous := if j = 1 then d.initialEnergy b else
           (x.dispatch (predecessor h j) (j-1)).energy b
       now.energy b = previous - now.beforeLoss b*d.step t ∧
       0 ≤ now.energy b ∧ now.energy b ≤ d.energyCapacity b ∧
       now.actualP b^2 + now.actualQ b^2 ≤ x.installed b^2 ∧
       ∀ l, now.actualP b ≤ d.slope b l*now.beforeLoss b+d.intercept b l

private def operating {p : Parameter} (d : Input p) (x : Policy p) (h : History p) : Prop :=
  ∀ t : T p, let j := t.val+1
             start h ≤ j → balances d (x.dispatch h j) t ∧
               lines d (x.dispatch h j) h j ∧ generators d x h j ∧ batteries d x h t

private def investment {p : Parameter} (d : Input p) (x : Policy p) : Prop :=
  ∀ b, 0 ≤ x.installed b ∧ x.installed b ≤ d.powerCapacity b

private def realizedCost {p : Parameter} (d : Input p) (x : Policy p) (h : History p) (stop : Nat) : ℝ :=
  ∑ t : T p, if start h ≤ t.val+1 ∧ t.val+1 < stop then
    let a := x.dispatch h (t.val+1)
    (∑ i, d.penalty*(a.shortageP i+a.surplusP i+a.shortageQ i+a.surplusQ i)) +
    ∑ g, (d.quadraticCost g*(a.active g)^2 + d.linearCost g*a.active g)
  else 0

-- Each recursive call starts at least one period later. A depth of T+1
-- therefore evaluates every within-horizon node, including the last period.
private def expectedCost {p : Parameter} (d : Input p) (x : Policy p) :
    Nat → History p → ℝ
  | 0, _ => 0
  | fuel+1, h => ∑ wait : T p, ∑ o : O p,
      let j := earliestBase d h+wait.val+1
      d.waitingMass wait*d.scenarioMass o*(realizedCost d x h j +
        if j ≤ p.periods then expectedCost d x fuel ((j,o)::h) else 0)

private def radial {p : Parameter} (d : Input p) : Prop :=
  p.buses = p.lines+1 ∧
  ∀ a b : N p, Relation.ReflTransGen (fun i j => ∃ e,
      (d.tail e = i ∧ d.head e = j) ∨ (d.tail e = j ∧ d.head e = i)) a b

private def observation {p : Parameter} (d : Input p) (x : Policy p) : Plan p := by
  classical
  exact ⟨x.installed, fun h t => if eligible d h ∧ start h ≤ t ∧ t ≤ p.periods
            then some (x.dispatch h t) else none⟩

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Policy p
  accepts := fun d => 0 < p.periods ∧ radial d ∧ 0 ≤ d.bigM ∧
    (∀ t, 0 < d.step t ∧ 0 ≤ d.waitingMass t) ∧ (∑ t, d.waitingMass t) = 1 ∧
    (∀ o, 0 ≤ d.scenarioMass o) ∧ (∑ o, d.scenarioMass o) = 1 ∧
    (∀ g, 0 ≤ d.quadraticCost g ∧ 0 ≤ d.maxActive g ∧ d.minReactive g ≤ d.maxReactive g ∧
          d.rampDown g ≤ 0 ∧ 0 ≤ d.rampUp g) ∧
    (∀ i, d.minVoltage i ≤ d.maxVoltage i) ∧ (∀ e, 0 ≤ d.thermal e) ∧
    (∀ b, 0 ≤ d.initialEnergy b ∧ d.initialEnergy b ≤ d.energyCapacity b ∧
          0 ≤ d.powerCapacity b ∧ ∃ l, d.intercept b l = 0) ∧
    -- A.5: the finite-dimensional nominal region is convex. For convex sets
    -- in finite dimensions, nonempty relative interior is equivalent to nonemptiness.
    ∃ x, investment d x ∧ operating d x []
  feasible := fun d x => investment d x ∧ ∀ h, eligible d h → operating d x h
  observe := observation
  value := fun d x => (∑ b, d.investCost b*x.installed b) + expectedCost d x (p.periods+1) []
  sense := .min
end
end WholeReference
