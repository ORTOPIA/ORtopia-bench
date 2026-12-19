import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  factories : Nat
  orders : Nat
  lots : Nat
  extraTrucks : Nat

abbrev Site (p : Parameter) := Fin p.factories
abbrev Order (p : Parameter) := Fin p.orders
abbrev Lot (p : Parameter) := Fin p.lots
abbrev Truck (p : Parameter) := Fin (p.extraTrucks+1)
structure Input (p : Parameter) where
  parent : Lot p → Order p
  pickup : Lot p → Site p
  dropoff : Lot p → Site p
  qty : Lot p → ℝ
  parentQty : Order p → ℝ
  release : Lot p → ℝ
  deadline : Order p → ℝ
  loadTime : Lot p → ℝ
  unloadTime : Lot p → ℝ
  origin : Truck p → Site p
  available : Truck p → ℝ
  capacity : Truck p → ℝ
  docks : Site p → Nat
  travel : Site p → Site p → ℝ
  distance : Site p → Site p → ℝ
  setup : ℝ
  penalty : ℝ

inductive Event (p : Parameter)
| pickup : Lot p → Nat → Event p
| delivery : Lot p → Event p
deriving DecidableEq
structure Visit (p : Parameter) where
  site : Site p
  dock : Nat
  arrival : ℝ
  start : ℝ
  finish : ℝ
  events : List (Event p)
abbrev Plan (p : Parameter) := Truck p → List (Visit p)
structure Decision (p : Parameter) where
  routes : Plan p
  completed : Order p → ℝ
abbrev Value (_ : Parameter) := ℝ

def isEvent {p : Parameter} (l : Lot p) (pick : Bool) : Event p → Bool
  | .pickup q _ => decide (l=q) && pick
  | .delivery q => decide (l=q) && !pick

def duration {p : Parameter} (d : Input p) : Event p → ℝ
  | .pickup l _ => d.loadTime l
  | .delivery l => d.unloadTime l

def processEvents {p : Parameter} (d : Input p) (t : Truck p) (v : Visit p) :
    List (Lot p) → List (Event p) → List (Lot p) → Prop
  | stack, [], out => stack = out
  | stack, .pickup l h :: es, out =>
    d.pickup l = v.site ∧ d.release l ≤ (h : ℝ)*600 ∧ (h : ℝ)*600 ≤ v.start ∧
    ((l::stack).map d.qty).sum ≤ d.capacity t ∧ processEvents d t v (l::stack) es out
  | stack, .delivery l :: es, out => ∃ tail,
    stack = l::tail ∧ d.dropoff l = v.site ∧ (tail.map d.qty).sum ≤ d.capacity t ∧
    processEvents d t v tail es out

def processVisits {p : Parameter} (d : Input p) (t : Truck p) :
    Site p → ℝ → List (Lot p) → List (Visit p) → Prop
  | _, _, stack, [] => stack = []
  | prev, time, stack, v :: vs =>
    time + d.travel prev v.site ≤ v.arrival ∧ v.arrival ≤ v.start ∧
    v.finish-v.start = d.setup + (v.events.map (duration d)).sum ∧ 1 ≤ v.dock ∧ v.dock ≤ d.docks v.site ∧
    (vs = [] → ∃ l earlier, v.events = earlier ++ [.delivery l]) ∧
    ∃ out, processEvents d t v stack v.events out ∧ processVisits d t v.site v.finish out vs

def visitCount {p : Parameter} (route : List (Visit p)) (l : Lot p) (pick : Bool) : Nat :=
  ((route.bind Visit.events).filter (isEvent l pick)).length

def routeDistance {p : Parameter} (d : Input p) : Site p → List (Visit p) → ℝ
  | _, [] => 0
  | prev, v :: vs => d.distance prev v.site + routeDistance d v.site vs

def docksFree {p : Parameter} (x : Plan p) : Prop :=
  ∀ t u (i j : Nat) v w, (t ≠ u ∨ i ≠ j) → (x t).get? i = some v → (x u).get? j = some w →
    v.site = w.site → v.dock = w.dock → v.finish ≤ w.start ∨ w.finish ≤ v.start

def finishAt {p : Parameter} (d : Input p) (x : Plan p) (o : Order p) (time : ℝ) : Prop :=
  ∃ t v l, v ∈ x t ∧ .delivery l ∈ v.events ∧ d.parent l = o ∧ v.finish = time

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Decision p
  accepts := fun d => (∀ l, 0 < d.qty l ∧ 0 ≤ d.loadTime l ∧ 0 ≤ d.unloadTime l ∧
    0 ≤ d.release l ∧ d.release l ≤ 86400) ∧ (∀ o, (∃ l, d.parent l = o) ∧
    (∑ l, if d.parent l = o then d.qty l else 0) = d.parentQty o) ∧ 0 ≤ d.setup ∧
    (∀ i j, 0 ≤ d.travel i j ∧ 0 ≤ d.distance i j) ∧ (∀ t, 0 < d.capacity t)
  feasible := fun d x => (∀ t, processVisits d t (d.origin t) (d.available t) [] (x.routes t)) ∧
    (∀ l, (∑ t, visitCount (x.routes t) l true) = 1 ∧ (∑ t, visitCount (x.routes t) l false) = 1) ∧
    docksFree x.routes ∧ ∀ o, finishAt d x.routes o (x.completed o) ∧ ∀ z, finishAt d x.routes o z → z ≤ x.completed o
  observe := fun _ x => x.routes
  value := fun d x => d.penalty * (∑ o, max 0 ((x.completed o-d.deadline o)/3600)) +
    (∑ t, routeDistance d (d.origin t) (x.routes t)) / (p.extraTrucks+1 : Nat)
  sense := .min

end
end WholeReference
