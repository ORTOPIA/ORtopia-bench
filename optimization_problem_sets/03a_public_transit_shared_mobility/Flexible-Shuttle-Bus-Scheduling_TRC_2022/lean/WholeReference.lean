import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  buses : Nat
  groups : Nat
  extraTrips : Nat
  extraStops : Nat

abbrev Bus (p : Parameter) := Fin p.buses
abbrev Group (p : Parameter) := Fin p.groups
abbrev Trip (p : Parameter) := Fin (p.extraTrips+1)
abbrev Stop (p : Parameter) := Fin (p.extraStops+1)
inductive State where
  | idle | dwelling | travelling
  deriving DecidableEq

structure Input (p : Parameter) where
  state : Bus p → State
  position : Bus p → Stop p
  history : Bus p → Stop p → ℝ
  remaining : Bus p → ℝ
  distance : Stop p → ℝ
  slow : Bus p → ℝ
  fast : Bus p → ℝ
  capacity : Bus p → ℝ
  cost : Bus p → ℝ
  origin : Group p → Stop p
  destination : Group p → Stop p
  size : Group p → ℝ
  onboard : Group p → Option (Bus p × Trip p)
  historicalPickup : Group p → ℝ
  requested : Group p → ℝ
  now : ℝ
  boardTime : ℝ
  exitTime : ℝ
  turnaround : ℝ
  maxDwell : ℝ
  window : ℝ
  bigM : ℝ
  waitWeight : ℝ
  rideWeight : ℝ
  tripWeight : ℝ

structure Plan (p : Parameter) where
  active : Bus p → Trip p → Bool
  assign : Group p → Bus p × Trip p
  arrive : Bus p → Trip p → Stop p → ℝ
  depart : Bus p → Trip p → Stop p → ℝ
  load : Bus p → Trip p → Stop p → ℝ
  dwell : Bus p → Trip p → Stop p → ℝ
  pickup : Group p → ℝ
  dropoff : Group p → ℝ
  waitBound : ℝ

abbrev Value (_ : Parameter) := ℝ
def bit (b : Bool) : ℝ := if b then 1 else 0

def board {p : Parameter} (d : Input p) (x : Plan p) (b : Bus p) (k : Trip p) (i : Stop p) (onlyNew : Bool) : ℝ :=
  ∑ g, if x.assign g = (b,k) ∧ d.origin g = i ∧ (onlyNew = false ∨ d.onboard g = none) then d.size g else 0
def exits {p : Parameter} (d : Input p) (x : Plan p) (b : Bus p) (k : Trip p) (i : Stop p) : ℝ :=
  ∑ g, if x.assign g = (b,k) ∧ d.destination g = i then d.size g else 0

def firstStop {p : Parameter} (d : Input p) (b : Bus p) (k : Trip p) : Stop p :=
  if k = 0 ∧ d.state b ≠ .idle then d.position b else 0

def initial {p : Parameter} (d : Input p) (x : Plan p) (b : Bus p) : Prop :=
  let i := d.position b
  let arr := x.arrive b 0 i
  let dep := x.depart b 0 i
  match d.state b with
  | .idle => max d.now (d.history b (Fin.last p.extraStops) + d.turnaround) ≤ x.arrive b 0 0
  | .travelling => x.active b 0 = true ∧ d.remaining b / d.fast b ≤ arr-d.now ∧ arr-d.now ≤ d.remaining b / d.slow b
  | .dwelling => x.active b 0 = true ∧ arr = d.history b i ∧ d.now ≤ dep ∧
      d.history b i + d.boardTime * board d x b 0 i false ≤ dep ∧
      d.history b i + d.exitTime * exits d x b 0 i ≤ dep ∧ dep ≤ d.history b i + d.maxDwell

def station {p : Parameter} (d : Input p) (x : Plan p) (b : Bus p) (k : Trip p) (i : Stop p) : Prop :=
  let f := firstStop d b k
  let fresh := board d x b k i true
  let outflow := exits d x b k i
  let dwell := x.dwell b k i
  0 ≤ x.arrive b k i ∧ 0 ≤ x.depart b k i ∧ 0 ≤ x.load b k i ∧ 0 ≤ dwell ∧
  (f ≤ i → x.load b k i ≤ d.capacity b) ∧
  (f ≤ i → (k ≠ 0 ∨ d.state b ≠ .dwelling ∨ f < i) →
    x.depart b k i - x.arrive b k i = dwell ∧ d.boardTime * fresh ≤ dwell ∧ d.exitTime * outflow ≤ dwell ∧
    dwell ≤ d.bigM * (fresh + outflow) ∧ dwell ≤ d.maxDwell) ∧
  (f ≤ i → ∀ g,
    let assignment : ℝ := if x.assign g = (b,k) then 1 else 0
    (d.onboard g = none → |x.pickup g - x.arrive b k i| ≤
      d.bigM * (2 - (if d.origin g = i then 1 else 0) - assignment)) ∧
    |x.dropoff g - x.arrive b k i| ≤ d.bigM * (2 - (if d.destination g = i then 1 else 0) - assignment))

def feasible {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  0 ≤ x.waitBound ∧
  (∀ g, 0 ≤ x.pickup g ∧ 0 ≤ x.dropoff g ∧ x.active (x.assign g).1 (x.assign g).2 = true ∧
    match d.onboard g with
    | some bk => x.assign g = bk ∧ x.pickup g = d.historicalPickup g ∧ d.now ≤ x.dropoff g
    | none => d.requested g ≤ x.pickup g ∧ x.pickup g - d.requested g ≤ x.waitBound ∧
        ((x.assign g).2 = 0 → d.state (x.assign g).1 ≠ .idle → d.position (x.assign g).1 ≤ d.origin g)) ∧
  (∀ b, initial d x b) ∧ (∀ b k i, station d x b k i) ∧
  (∀ b k, x.load b k 0 = board d x b k 0 false ∧ x.load b k (Fin.last p.extraStops) = 0) ∧
  (∀ b k (i j : Stop p), i.val+1 = j.val → j.val < p.extraStops →
    x.load b k j - x.load b k i = board d x b k j false - exits d x b k j) ∧
  (∀ b k (i j : Stop p), i.val+1 = j.val → firstStop d b k ≤ i →
    d.distance i / d.fast b ≤ x.arrive b k j - x.depart b k i ∧
    x.arrive b k j - x.depart b k i ≤ d.distance i / d.slow b) ∧
  (∀ b (k h : Trip p), k.val+1 = h.val → (x.active b h = true → x.active b k = true) ∧
    x.depart b k (Fin.last p.extraStops) + d.turnaround ≤ x.arrive b h 0) ∧
  (∀ b k, d.state b = .idle ∨ k ≠ 0 →
    (x.active b k = true → ∃ g, x.assign g = (b,k)) ∧
    d.now - d.bigM*(1-bit (x.active b k)) ≤ x.arrive b k 0 ∧
    x.arrive b k 0 ≤ d.now + d.window + d.bigM*(1-bit (x.active b k)))

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => (∀ g, 0 < d.size g ∧ d.origin g < d.destination g) ∧
    (∀ b, 0 < d.slow b ∧ d.slow b ≤ d.fast b)
  feasible := feasible
  observe := fun _ x => x
  value := fun d x => d.waitWeight * (∑ g, if d.onboard g = none then d.size g*(x.pickup g-d.requested g) else 0) +
    d.rideWeight * (∑ g, d.size g*(x.dropoff g-x.pickup g)) +
    d.tripWeight * (∑ b, ∑ k, d.cost b * bit (x.active b k))
  sense := .min

end
end WholeReference
