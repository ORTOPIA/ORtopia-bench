import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
namespace WasteTwoDay
noncomputable section
open scoped BigOperators
structure Parameter where
  points : Nat
  copies : Nat
  points_pos : 0 < points
  copies_pos : 0 < copies
abbrev Node (p : Parameter) := Sum Bool (Sum (Fin p.points) (Fin p.copies))
def point {p : Parameter} (i : Fin p.points) : Node p := .inr (.inl i)
def unload {p : Parameter} (i : Fin p.copies) : Node p := .inr (.inr i)
def depot {p : Parameter} (day : Bool) : Node p := .inl day
structure Input (p : Parameter) where
  initial : Fin p.points → ℝ
  low : Fin p.points → ℝ
  high : Fin p.points → ℝ
  capacity : Fin p.points → ℝ
  secondMean : Fin p.points → ℝ
  overflow : Fin p.points → ℝ
  truckCapacity : ℝ
  fixedCost : ℝ
  distanceRate : ℝ
  timeRate : ℝ
  psi : ℝ
  detour : Bool → Fin p.points → ℝ
  distance : Node p → Node p → ℝ
  travel : Bool → Node p → Node p → ℝ
  service : Node p → ℝ
  latest : Node p → ℝ
  durationLimit : Bool → ℝ
  truck_pos : 0 < truckCapacity
  rates : 0 ≤ fixedCost ∧ 0 ≤ timeRate ∧ 0 ≤ distanceRate ∧ 0 ≤ psi ∧ psi ≤ 1
  levelBounds : ∀ i, 0 < initial i ∧ initial i < low i ∧ 2 < high i - low i ∧
    high i - low i < low i ∧ high i ≤ capacity i ∧ 2 < secondMean i ∧ secondMean i + 2 < low i
  serviceBounds : (∀ day, service (depot day) = 0) ∧ (∀ i, 0 < service (point i)) ∧
    (∀ j, 0 < service (unload j))
  windows : ∀ v, 0 ≤ latest v
  arcBounds : ∀ a b, a ≠ b → 0 ≤ distance a b ∧ ∀ t, 0 ≤ travel t a b
  limits : ∀ t, 0 < durationLimit t ∧ ∀ j, durationLimit t < 2 * service (unload j)
  detourNonneg : ∀ t i, 0 ≤ detour t i
structure Plan (p : Parameter) where
  order : Bool → Fin p.points ≃ Fin p.points
  disposal : Bool → Fin p.copies
  start : Bool → Node p → ℝ
  high : Bool → Fin p.points → Bool
def target {p} (d : Input p) (x : Plan p) (day : Bool) (i : Fin p.points) : ℝ :=
  if x.high day i then d.high i else d.low i
def pickup {p} (d : Input p) (x : Plan p) (day : Bool) (i : Fin p.points) : ℝ :=
  target d x day i - (if day then target d x false i - d.low i else d.initial i)
def load {p} (d : Input p) (x : Plan p) (day : Bool) : ℝ := ∑ i, pickup d x day i
def route {p} (x : Plan p) (day : Bool) : List (Node p) :=
  depot day :: (List.ofFn (fun i => point (x.order day i)) ++ [unload (x.disposal day), depot (!day)])
def arcs {p} (x : Plan p) (day : Bool) : List (Node p × Node p) :=
  (route x day).zip ((route x day).drop 1)
def duration {p} (x : Plan p) (day : Bool) : ℝ :=
  x.start day (depot (!day)) - x.start day (depot day)
def feasible {p} (d : Input p) (x : Plan p) : Prop := ∀ t : Bool,
  load d x t ≤ d.truckCapacity ∧ duration x t ≤ d.durationLimit t ∧
  (∀ v, 0 ≤ x.start t v ∧ x.start t v ≤ d.latest v ∧ (v ∉ route x t → x.start t v = 0)) ∧
  (∀ e ∈ arcs x t, x.start t e.1 + d.service e.1 + d.travel t e.1 e.2 ≤ x.start t e.2)
def routing {p} (d : Input p) (x : Plan p) : ℝ := ∑ t : Bool,
  (d.fixedCost + d.distanceRate * ((arcs x t).map (fun e => d.distance e.1 e.2)).sum +
    d.timeRate * duration x t)
def overflow {p} (d : Input p) (x : Plan p) : ℝ :=
  ∑ i, if x.high false i then 0 else d.overflow i / 2
def failureProbability {p} (d : Input p) (x : Plan p) : ℝ :=
  (∑ e : Fin p.points → Bool, if d.truckCapacity < load d x true +
    (∑ i : Fin p.points, if e i then (2:ℝ) else -2) then (1:ℝ) else 0) / (2^p.points : ℝ)
def routeFailure {p} (d : Input p) (x : Plan p) : ℝ :=
  d.psi * ((∑ i, d.detour true i) / p.points) * failureProbability d x
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun _ => True
  feasible := feasible
  observe := fun _ x => x
  value := fun d x => routing d x + overflow d x + routeFailure d x
  sense := .min
end
end WasteTwoDay
