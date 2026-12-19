import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

structure Parameter where
  sites : Nat
  tasks : Nat
  drones : Nat
abbrev Task (p : Parameter) := Fin p.tasks
abbrev Drone (p : Parameter) := Fin p.drones
structure Input (p : Parameter) where
  origin : Task p → (Fin p.sites)
  destination : Task p → (Fin p.sites)
  release : Task p → ℝ
  home : Drone p → (Fin p.sites)
  initial : (Fin p.sites) → Nat
  capacity : (Fin p.sites) → Nat
  distance : (Fin p.sites) → (Fin p.sites) → ℝ
  loadTime : ℝ
  speed : ℝ

abbrev Plan (p : Parameter) := (Fin p.sites) → (Fin p.sites) → Nat
abbrev Value (_ : Parameter) := ℝ
structure Flight (p : Parameter) where
  task : Option (Task p)
  startSite : (Fin p.sites)
  endSite : (Fin p.sites)
  ready : ℝ

-- Physical vehicle names and the execution schedule witness the feasibility
-- of the selected empty-leg counts. Different drones may fly concurrently.
structure Raw (p : Parameter) where
  empty : Plan p
  schedule : Drone p → List (Flight p)

def handle {p : Parameter} (d : Input p) (e : Flight p) : ℝ :=
  if e.task.isSome then d.loadTime else 0
def depart {p : Parameter} (d : Input p) (e : Flight p) := e.ready + handle d e
def arrive {p : Parameter} (d : Input p) (e : Flight p) :=
  depart d e + 1000*d.distance e.startSite e.endSite / d.speed

def legalSchedule {p : Parameter} (d : Input p) (atSite : (Fin p.sites)) (available : ℝ) : List (Flight p) → Prop
  | [] => True
  | e :: rest =>
    e.startSite = atSite ∧ available ≤ e.ready ∧
    (match e.task with
      | none => e.startSite ≠ e.endSite ∧ 0 ≤ e.ready
      | some h => d.origin h = e.startSite ∧ d.destination h = e.endSite ∧ d.release h ≤ e.ready) ∧
    legalSchedule d e.endSite (arrive d e + handle d e) rest

def countFlights {p : Parameter} (x : Raw p) (pred : Flight p → Prop) : Nat := by
  classical exact ∑ k, ((x.schedule k).filter (fun e => decide (pred e))).length

def countTasks {p : Parameter} (pred : Task p → Prop) : Nat := by
  classical exact ∑ h : Task p, if pred h then 1 else 0

def finalStock {p : Parameter} (d : Input p) (x : Raw p) (v : (Fin p.sites)) : Int :=
  (d.initial v : Int) - (countTasks fun h => d.origin h = v : Nat) +
    (countTasks fun h => d.destination h = v : Nat) -
    (∑ j, (x.empty v j : Int)) + ∑ i, (x.empty i v : Int)

def cuts {p : Parameter} (d : Input p) (x : Raw p) : Prop := by
  classical exact ∀ W : Finset (Fin p.sites), W.Nonempty → (∀ v ∈ W, d.initial v = 0) →
    (∃ h, d.origin h ∈ W ∨ d.destination h ∈ W) →
    (∀ h, d.origin h ∈ W ↔ d.destination h ∈ W) →
    1 ≤ ∑ i, ∑ j, if (i ∈ W ∧ j ∉ W) ∨ (j ∈ W ∧ i ∉ W) then x.empty i j else 0

def parked {p : Parameter} (d : Input p) (x : Raw p) (v : (Fin p.sites)) (t : ℝ) : Int :=
  (d.initial v : Int) + (countFlights x fun e => e.endSite = v ∧ arrive d e ≤ t : Nat) -
    (countFlights x fun e => e.startSite = v ∧ depart d e ≤ t : Nat)

def feasible {p : Parameter} (d : Input p) (x : Raw p) : Prop :=
  (∀ v, x.empty v v = 0 ∧ 0 ≤ finalStock d x v ∧ finalStock d x v ≤ d.capacity v) ∧ cuts d x ∧
  (∀ k, legalSchedule d (d.home k) 0 (x.schedule k)) ∧
  (∀ h : Task p, countFlights x (fun e => e.task = some h) = 1) ∧
  (∀ i j, countFlights x (fun e => e.task = none ∧ e.startSite = i ∧ e.endSite = j) = x.empty i j) ∧
  (∀ v t, 0 ≤ parked d x v t ∧ parked d x v t ≤ d.capacity v)

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Raw p
  accepts := fun d => 0 < d.speed ∧ 0 ≤ d.loadTime ∧ (∀ i j, 0 ≤ d.distance i j) ∧
    ∀ v, d.initial v ≤ d.capacity v ∧ (∑ k : Drone p, if d.home k = v then 1 else 0 : Nat) = d.initial v
  feasible := feasible
  observe := fun _ x => x.empty
  value := fun d x => ∑ i, ∑ j, d.distance i j*x.empty i j
  sense := .min

end
end WholeReference
