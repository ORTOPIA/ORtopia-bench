import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  trains : Nat
  extraStations : Nat
  horizon : Nat
  scenarios : Nat
  groups : Fin scenarios → Nat
  extraModules : Nat

abbrev Train (p : Parameter) := Fin p.trains
abbrev Station (p : Parameter) := Fin (p.extraStations+2)
abbrev Minute (p : Parameter) := Fin p.horizon
abbrev Scenario (p : Parameter) := Fin p.scenarios
abbrev Group (p : Parameter) (w : Scenario p) := Fin (p.groups w)
abbrev Size (p : Parameter) := Fin (p.extraModules+1)
def clock {p : Parameter} (t : Minute p) := t.val+1
def modules {p : Parameter} (m : Size p) := m.val+1

structure Input (p : Parameter) where
  probability : Scenario p → ℝ
  origin : (w : Scenario p) → Group p w → Station p
  destination : (w : Scenario p) → Group p w → Station p
  arrives : (w : Scenario p) → Group p w → Nat
  riders : (w : Scenario p) → Group p w → Nat
  baseline : Train p → ℤ
  adjustmentLow : Train p → ℤ
  adjustmentHigh : Train p → ℤ
  dwellLow : Train p → Station p → ℝ
  dwellHigh : Train p → Station p → ℝ
  travel : Station p → Minute p → ℝ
  acceleration : Train p → Station p → ℝ
  deceleration : Train p → Station p → ℝ
  headway : ℝ
  directArc : Station p → Station p → Minute p → Bool
  directTime : Station p → Station p → Minute p → Nat
  capacity : Nat
  inventory : Station p → Nat
  inventoryLimit : Station p → Nat
  scheduledCost : Station p → Size p → ℝ
  directCost : Station p → Station p → Size p → ℝ
  passengerWeight : ℝ
  operatingWeight : ℝ
  timeValue : ℝ
  waitingWeight : ℝ
  ridingWeight : ℝ

structure Timetable (p : Parameter) where
  stops : Train p → Station p → Bool
  arrival : Train p → Station p → Minute p
  departure : Train p → Station p → Minute p
structure Response (p : Parameter) (w : Scenario p) where
  consist : Train p → Station p → Size p
  direct : Station p → Station p → Minute p → Option (Size p)
  service : Group p w → Sum (Train p) (Minute p)
structure Plan (p : Parameter) where
  shared : Timetable p
  response : (w : Scenario p) → Response p w

abbrev Value (_ : Parameter) := ℝ
def bit (b : Bool) : ℝ := if b then 1 else 0

def timetableOk {p : Parameter} (d : Input p) (x : Timetable p) : Prop :=
  (∀ i, d.adjustmentLow i ≤ (clock (x.arrival i 0) : ℤ)-d.baseline i ∧
    (clock (x.arrival i 0) : ℤ)-d.baseline i ≤ d.adjustmentHigh i ∧ x.stops i 0 = true ∧
    x.stops i (Fin.last (p.extraStations+1)) = true) ∧
  (∀ i u, let dwell : ℝ := clock (x.departure i u) - clock (x.arrival i u)
          0 ≤ dwell ∧ d.dwellLow i u*bit (x.stops i u) ≤ dwell ∧ dwell ≤ d.dwellHigh i u*bit (x.stops i u)) ∧
  (∀ i (u v : Station p), u.val+1 = v.val → (clock (x.arrival i v) : ℝ) = clock (x.departure i u) +
    d.travel u (x.departure i u) - d.acceleration i u*(1-bit (x.stops i u)) - d.deceleration i v*(1-bit (x.stops i v))) ∧
  (∀ (i j : Train p) u, i.val+1 = j.val → (clock (x.departure i u) : ℝ) + d.headway ≤ clock (x.departure j u))

def departs {p : Parameter} (x : Timetable p) (u : Station p) : Sum (Train p) (Minute p) → Nat
  | .inl i => clock (x.departure i u)
  | .inr t => clock t

def available {p : Parameter} (d : Input p) (x : Plan p) (w : Scenario p) (g : Group p w) :
    Sum (Train p) (Minute p) → Prop
  | .inl i => x.shared.stops i (d.origin w g) = true ∧ x.shared.stops i (d.destination w g) = true ∧
      d.arrives w g ≤ clock (x.shared.departure i (d.origin w g))
  | .inr t => ((x.response w).direct (d.origin w g) (d.destination w g) t).isSome = true ∧ d.arrives w g ≤ clock t

def directModules {p : Parameter} {w : Scenario p} (r : Response p w) (u v : Station p) (t : Minute p) : Nat :=
  ((r.direct u v t).map modules).getD 0

def stock {p : Parameter} (d : Input p) (x : Plan p) (w : Scenario p) (u v : Station p) (t : Minute p) : ℤ :=
  let r := x.response w
  (d.inventory v : ℤ) +
    (∑ i, if clock (x.shared.arrival i v) ≤ clock t then (modules (r.consist i u) : ℤ) else 0) +
    (∑ a, ∑ b, if clock b + d.directTime a v b ≤ clock t then (directModules r a v b : ℤ) else 0) -
    (∑ i, if clock (x.shared.departure i v) ≤ clock t then (modules (r.consist i v) : ℤ) else 0) -
    ∑ a, ∑ b, if b ≤ t then (directModules r v a b : ℤ) else 0

def responseOk {p : Parameter} (d : Input p) (x : Plan p) (w : Scenario p) : Prop :=
  let r := x.response w
  (∀ u v t, (r.direct u v t).isSome = true → d.directArc u v t = true ∧ u < v) ∧
  (∀ g, available d x w g (r.service g) ∧ ∀ a, available d x w g a → a ≠ r.service g →
    departs x.shared (d.origin w g) (r.service g) < departs x.shared (d.origin w g) a) ∧
  (∀ i u, (∑ g, if r.service g = .inl i ∧ d.origin w g ≤ u ∧ u < d.destination w g then d.riders w g else 0)
    ≤ d.capacity * modules (r.consist i u)) ∧
  (∀ u v t, (∑ g, if r.service g = .inr t ∧ d.origin w g = u ∧ d.destination w g = v then d.riders w g else 0)
    ≤ d.capacity * directModules r u v t) ∧
  (∀ (u v : Station p) t, u.val+1 = v.val → v.val < p.extraStations+1 → 0 ≤ stock d x w u v t ∧
    stock d x w u v t ≤ d.inventoryLimit v)

def passengerCost {p : Parameter} (d : Input p) (x : Plan p) (w : Scenario p) (g : Group p w) : ℝ :=
  let u := d.origin w g
  let v := d.destination w g
  let service := (x.response w).service g
  let riding : ℝ := match service with
    | .inl i => (clock (x.shared.arrival i v) : ℝ) - clock (x.shared.departure i u)
    | .inr t => d.directTime u v t
  d.riders w g * (d.waitingWeight*(departs x.shared u service - d.arrives w g : ℝ) + d.ridingWeight*riding)

def cost {p : Parameter} (d : Input p) (x : Plan p) (w : Scenario p) : ℝ :=
  let r := x.response w
  d.passengerWeight*d.timeValue*(∑ g, passengerCost d x w g) + d.operatingWeight *
    ((∑ i, ∑ u : Station p, if u.val < p.extraStations+1 then d.scheduledCost u (r.consist i u) else 0) +
      ∑ u, ∑ v, ∑ t, ((r.direct u v t).map (d.directCost u v)).getD 0)

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => 0 < p.horizon ∧ (∀ w, 0 ≤ d.probability w) ∧ (∑ w, d.probability w) = 1 ∧
    (∀ w g, 1 ≤ d.arrives w g ∧ d.origin w g < d.destination w g) ∧ (∀ u v t, d.directArc u v t = true → 0 < d.directTime u v t)
  feasible := fun d x => timetableOk d x.shared ∧ ∀ w, responseOk d x w
  observe := fun _ x => x
  value := fun d x => ∑ w, d.probability w * cost d x w
  sense := .min

end
end WholeReference
