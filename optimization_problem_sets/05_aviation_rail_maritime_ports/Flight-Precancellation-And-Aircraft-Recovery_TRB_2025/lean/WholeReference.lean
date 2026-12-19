import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

structure Parameter where
  flights : Nat
  aircraft : Nat
  airports : Nat
  scenarios : Nat
  bases : Nat
  copies : Fin scenarios → Nat
  slots : Fin scenarios → Nat
abbrev L (p : Parameter) := Fin p.flights
abbrev A (p : Parameter) := Fin p.aircraft
abbrev E (p : Parameter) := Fin p.airports
abbrev S (p : Parameter) := Fin p.scenarios
abbrev B (p : Parameter) := Fin p.bases
abbrev Copy {p : Parameter} (s : S p) := Fin (p.copies s)
abbrev Slot {p : Parameter} (s : S p) := Fin (p.slots s)
structure Input (p : Parameter) where
  probability : S p → ℝ
  advanceCost : L p → ℝ
  liveCost : S p → L p → ℝ
  shortageCost : B p → ℝ
  required : B p → Nat
  baseAirport : B p → E p
  startAirport : S p → A p → E p
  ready : S p → A p → ℝ
  horizon : S p → ℝ
  copyOf : (s : S p) → Copy s → L p
  origin : L p → E p
  dest : L p → E p
  scheduled : L p → ℝ
  departure : (s : S p) → Copy s → ℝ
  arrival : (s : S p) → Copy s → ℝ
  compatible : (s : S p) → A p → Copy s → Bool
  turn : S p → A p → L p → L p → ℝ
  swapCost : A p → L p → ℝ
  delayCost : (s : S p) → Copy s → ℝ
  -- Airport/interval membership of each departure and arrival, as supplied
  -- by the finite time-space network (including its boundary convention).
  departureInSlot : (s : S p) → Slot s → Copy s → Bool
  arrivalInSlot : (s : S p) → Slot s → Copy s → Bool
  capacity : (s : S p) → Slot s → Int
structure Plan (p : Parameter) where
  advanceCancel : L p → Bool
  liveCancel : S p → L p → Bool
  -- none = no selected route, some [] = selected idle route
  route : (s : S p) → A p → Option (List (Copy s))
  shortage : S p → B p → Nat
abbrev Value (_ : Parameter) := ℝ
private def bit (b : Bool) : Int := if b then 1 else 0
private def chain {p : Parameter} (d : Input p) (s : S p) (a : A p)
    (whereAt : E p) (atTime : ℝ) (previous : Option (L p)) : List (Copy s) → Prop
  | [] => atTime ≤ d.horizon s
  | c :: rest =>
    let f := d.copyOf s c
    d.compatible s a c = true ∧ d.origin f = whereAt ∧
    atTime + previous.elim 0 (fun last => d.turn s a last f) ≤ d.departure s c ∧
    chain d s a (d.dest f) (d.arrival s c) (some f) rest
private def selected {p : Parameter} (x : Plan p) (s : S p) (a : A p) := (x.route s a).getD []
private def uses {p : Parameter} (d : Input p) (s : S p) (o : Slot s) (c : Copy s) : Int :=
  bit (d.departureInSlot s o c) + bit (d.arrivalInSlot s o c)
private def atBase {p : Parameter} (d : Input p) (s : S p) (a : A p) (b : B p) (x : Plan p) : Int :=
  match x.route s a with
  | none => 0
  | some cs => if (cs.foldl (fun _ c => d.dest (d.copyOf s c)) (d.startAirport s a)) = d.baseAirport b then 1 else 0

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => (∀ s, 0 < d.probability s) ∧ (∑ s, d.probability s) = 1 ∧
    (∀ s l, d.advanceCost l < d.liveCost s l) ∧ (∀ b, 0 ≤ d.shortageCost b) ∧
    (∀ s c, d.scheduled (d.copyOf s c) ≤ d.departure s c ∧ d.departure s c ≤ d.arrival s c) ∧
    (∀ s a f g, 0 ≤ d.turn s a f g)
  feasible := fun d x =>
    (∀ s a cs, x.route s a = some cs →
      (cs.map (d.copyOf s)).Nodup ∧ chain d s a (d.startAirport s a) (d.ready s a) none cs) ∧
    (∀ s f, (∑ a, ((selected x s a).map (d.copyOf s)).count f : Int) +
      bit (x.advanceCancel f) + bit (x.liveCancel s f) = 1) ∧
    (∀ s o, (∑ a, ((selected x s a).map (uses d s o)).sum) ≤ d.capacity s o) ∧
    (∀ s b, (d.required b : Int) ≤ (∑ a, atBase d s a b x) + (x.shortage s b : Int))
  observe := fun _ x => x
  value := fun d x =>
    (∑ f, d.advanceCost f * (bit (x.advanceCancel f) : ℝ)) +
    ∑ s, d.probability s * ((∑ f, d.liveCost s f * (bit (x.liveCancel s f) : ℝ)) +
      (∑ a, ((selected x s a).map (fun c => d.swapCost a (d.copyOf s c) + d.delayCost s c)).sum) +
      ∑ b, d.shortageCost b * (x.shortage s b : ℝ))
  sense := .min
end
end WholeReference
