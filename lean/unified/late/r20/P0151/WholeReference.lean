import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  trains : Nat
  extraSegments : Fin trains → Nat
  stops : Fin trains → Nat
  stations : Nat
  depots : Nat
  sizes : Nat
  periods : Nat
  resourceIds : Nat
  serviceRecords : Nat

abbrev Train (p : Parameter) := Fin p.trains
abbrev Segment (p : Parameter) (k : Train p) := Fin (p.extraSegments k+1)
abbrev Stop (p : Parameter) (k : Train p) := Fin (p.stops k)
abbrev Record (p : Parameter) := Fin p.serviceRecords
structure Input (p : Parameter) where
  size : Fin p.sizes → Nat
  duration : (k : Train p) → Segment p k → Fin p.sizes → ℝ
  resource : (k : Train p) → Segment p k → Finset (Fin p.resourceIds)
  startDepot : Train p → Fin p.depots
  endDepot : Train p → Fin p.depots
  inventory : Fin p.depots → ℝ
  stockPerCar : ℝ
  horizon : Nat
  bigM : ℝ
  headway : ℝ
  couple : ℝ
  decouple : ℝ
  turnaround : ℝ
  dwell : ℝ
  periodStart : ℝ
  periodLength : ℝ
  station : (k : Train p) → Stop p k → Fin p.stations
  stationSegment : (k : Train p) → Stop p k → Segment p k
  serves : Record p → Train p
  boardAt : (h : Record p) → Stop p (serves h)
  leaveAt : (h : Record p) → Stop p (serves h)
  serviceOrder : Record p → Nat
  rate : Fin p.stations → Fin p.stations → Fin p.periods → ℝ

structure Plan (p : Parameter) where
  consist : Train p → Fin p.sizes
  start : (k : Train p) → Segment p k → Nat
  boarded : Record p → ℝ

abbrev Value (_ : Parameter) := ℝ
def origin {p : Parameter} (d : Input p) (h : Record p) := d.station (d.serves h) (d.boardAt h)
def destination {p : Parameter} (d : Input p) (h : Record p) := d.station (d.serves h) (d.leaveAt h)
def sameOD {p : Parameter} (d : Input p) (a b : Record p) : Prop :=
  origin d a = origin d b ∧ destination d a = destination d b
instance {p : Parameter} (d : Input p) (a b : Record p) : Decidable (sameOD d a b) := by unfold sameOD; infer_instance

def legal {p : Parameter} (d : Input p) : Prop :=
  0 < d.periodLength ∧ 0 ≤ d.bigM ∧ (∀ n, 0 < d.size n) ∧
  (∀ h, d.boardAt h < d.leaveAt h) ∧
  (∀ a b, sameOD d a b → d.serviceOrder a = d.serviceOrder b → a = b)

def stationTime {p : Parameter} (d : Input p) (x : Plan p) (k : Train p) (u : Stop p k) : ℝ :=
  x.start k (d.stationSegment k u)
def timestamp {p : Parameter} (d : Input p) (x : Plan p) (h : Record p) := stationTime d x (d.serves h) (d.boardAt h)
def trainSize {p : Parameter} (d : Input p) (x : Plan p) (k : Train p) : ℝ := d.size (x.consist k)
def depart {p : Parameter} (x : Plan p) (k : Train p) : ℝ := x.start k 0
def readyGap {p : Parameter} (d : Input p) (x : Plan p) (i j : Train p) : ℝ :=
  (x.start j (Fin.last (p.extraSegments j)) : ℝ) + d.decouple * (trainSize d x j-1) +
    d.turnaround + d.couple * (trainSize d x i-1) - depart x i

def periodBegin {p : Parameter} (d : Input p) (v : Fin p.periods) : ℝ :=
  d.periodStart + v.val*d.periodLength
def waiting {p : Parameter} (d : Input p) (x : Plan p) (h : Record p) : ℝ :=
  let time := timestamp d x h + d.dwell
  (∑ v : Fin p.periods, d.rate (origin d h) (destination d h) v *
    min d.periodLength (max 0 (time-periodBegin d v))) -
    ∑ a, if sameOD d a h ∧ d.serviceOrder a < d.serviceOrder h then x.boarded a else 0

def timesOk {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ k e, 1 ≤ x.start k e ∧ (x.start k e : ℝ) + d.duration k e (x.consist k) ≤ d.horizon ∧
    x.start k e ≤ d.horizon) ∧
  (∀ k (e f : Segment p k), e.val+1 = f.val →
    (x.start k f : ℝ) = x.start k e + d.duration k e (x.consist k)) ∧
  (∀ (i j : Train p) (e : Segment p i) (f : Segment p j), i < j →
    (∃ r, r ∈ d.resource i e ∧ r ∈ d.resource j f) →
    ∃ flag : Bool, let w : ℝ := if flag then 1 else 0
                   (x.start i e : ℝ) + d.duration i e (x.consist i) + d.headway - d.bigM*(1-w) ≤ x.start j f ∧
                   (x.start j f : ℝ) + d.duration j f (x.consist j) + d.headway - d.bigM*w ≤ x.start i e) ∧
  (∀ k u, ∃ (v : Fin p.periods) (offset : Nat), (offset : ℝ) ≤ d.periodLength ∧
    stationTime d x k u + d.dwell = periodBegin d v + offset)

def depotOk {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ i j, i ≠ j → d.startDepot i = d.startDepot j →
    let w : ℝ := if depart x i < depart x j then 1 else 0
    depart x i + 1 - d.bigM*(1-w) ≤ depart x j ∧ depart x j + 1 - d.bigM*w ≤ depart x i) ∧
  (∀ i j, d.startDepot i = d.endDepot j → |readyGap d x i j| ≤ d.bigM) ∧
  (∀ i, trainSize d x i ≤ d.inventory (d.startDepot i) -
    (∑ j, if d.startDepot j = d.startDepot i ∧ depart x j < depart x i then trainSize d x j else 0) +
    ∑ j, if d.endDepot j = d.startDepot i ∧ readyGap d x i j ≤ 0 then trainSize d x j else 0)

def feasible {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  timesOk d x ∧ depotOk d x ∧
  (∀ a b, sameOD d a b → d.serviceOrder a < d.serviceOrder b → timestamp d x a + 1 ≤ timestamp d x b) ∧
  (∀ h, 0 ≤ x.boarded h ∧ x.boarded h ≤ waiting d x h) ∧
  (∀ k (u : Stop p k),
    let prior := ∑ h, if d.serves h = k ∧ (d.boardAt h).val < u.val ∧ u.val < (d.leaveAt h).val then x.boarded h else 0
    let current := ∑ h, if d.serves h = k ∧ (d.boardAt h).val = u.val then x.boarded h else 0
    0 ≤ d.stockPerCar * trainSize d x k - prior ∧ current ≤ d.stockPerCar * trainSize d x k - prior)

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := legal
  feasible := feasible
  observe := fun _ x => x
  value := fun d x => ∑ h, (waiting d x h - x.boarded h)
  sense := .min

end
end WholeReference
