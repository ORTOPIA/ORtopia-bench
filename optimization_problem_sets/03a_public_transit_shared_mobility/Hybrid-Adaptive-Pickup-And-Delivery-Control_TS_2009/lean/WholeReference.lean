import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  vehicles : Nat
  passengers : Nat
  types : Nat
abbrev V (p : Parameter) := Fin p.vehicles
abbrev Person (p : Parameter) := Fin p.passengers
abbrev Branch (p : Parameter) := Fin p.types
structure Call (p : Parameter) where
  person : Person p
  origin : ℝ
  destination : ℝ
structure Stop (p : Parameter) where
  person : Person p
  pickup : Bool
  position : ℝ
structure Anchor (p : Parameter) where
  position : ℝ
  aboard : Finset (Person p)
  pending : List (Stop p)
structure Input (p : Parameter) where
  initial : V p → Anchor p
  speed : V p → ℝ
  capacity : V p → Nat
  oldCost : V p → ℝ
  alpha : ℝ
  forecastInterval : ℝ
  observed : Call p
  forecast : Branch p → Call p
  count : Branch p → Nat -- historical counts for the bin containing the forecast instant
structure Action (p : Parameter) where
  vehicle : V p
  pickup : Nat
  delivery : Nat
structure Plan (p : Parameter) where
  current : Action p
  next : Branch p → Action p
abbrev Value (_ : Parameter) := ℝ
def update {p : Parameter} (board : Finset (Person p)) (s : Stop p) :=
  if s.pickup then insert s.person board else board.erase s.person
def legal {p : Parameter} : Finset (Person p) → List (Stop p) → Prop
  | board, [] => board = ∅
  | board,s::rest => (if s.pickup then s.person ∉ board else s.person ∈ board) ∧ legal (update board s) rest
def fits {p : Parameter} (cap : Nat) : Finset (Person p) → List (Stop p) → Prop
  | board,[] => board.card ≤ cap
  | board,s::rest => board.card ≤ cap ∧ fits cap (update board s) rest
def issue {p : Parameter} (fleet : V p → Anchor p) (c : Call p) (a : Action p) (v : V p) : List (Stop p) :=
  let prior := (fleet v).pending
  if v ≠ a.vehicle then prior else
    let first := prior.take (a.pickup-1) ++ [⟨c.person,true,c.origin⟩] ++ prior.drop (a.pickup-1)
    first.take (a.delivery-1) ++ [⟨c.person,false,c.destination⟩] ++ first.drop (a.delivery-1)
def admissible {p : Parameter} (fleet : V p → Anchor p) (c : Call p) (a : Action p) :=
  1 ≤ a.pickup ∧ a.pickup < a.delivery ∧ a.delivery ≤ (fleet a.vehicle).pending.length+2 ∧
    ∀ v, legal (fleet v).aboard (issue fleet c a v)
def advance {p : Parameter} (speed : ℝ) : ℝ → Finset (Person p) → List (Stop p) → ℝ → Anchor p
  | pos,board,[],_ => ⟨pos,board,[]⟩
  | pos,board,s::rest,elapsed =>
    let leg := |s.position-pos|/speed
    if leg ≤ elapsed then advance speed s.position (update board s) rest (elapsed-leg)
    else ⟨pos+(s.position-pos)*(elapsed/leg),board,s::rest⟩
def nextFleet {p : Parameter} (d : Input p) (a : Action p) (v : V p) :=
  let b := d.initial v
  advance (d.speed v) b.position b.aboard (issue d.initial d.observed a v) d.forecastInterval
def price {p : Parameter} (alpha speed : ℝ) : ℝ → Finset (Person p) → List (Stop p) → ℝ → ℝ
  | _,_,[],_ => 0
  | pos,board,s::rest,elapsed =>
    let leg := |s.position-pos|/speed
    let leave := elapsed+leg
    ((board.card:ℝ)+1)*leg+(if s.pickup then alpha*leave else 0)+price alpha speed s.position (update board s) rest leave
def fresh {p : Parameter} (d : Input p) (l : Person p) :=
  ∀ v, l ∉ (d.initial v).aboard ∧ ∀ s ∈ (d.initial v).pending, s.person ≠ l
-- The archived constant-speed, zero-operation-time cases never activate the
-- source's unspecified overload penalty, even when screening all route pairs.
def domain {p : Parameter} (d : Input p) : Prop :=
  0 < p.vehicles ∧ 0 < (∑ h, d.count h) ∧ 0 ≤ d.forecastInterval ∧
  (∀ v, 0 < d.speed v ∧ legal (d.initial v).aboard (d.initial v).pending ∧
    fits (d.capacity v) (d.initial v).aboard (d.initial v).pending) ∧
  (∀ v w, v ≠ w → ∀ l, (l ∈ (d.initial v).aboard ∨ ∃ s ∈ (d.initial v).pending, s.person=l) →
    l ∉ (d.initial w).aboard ∧ ∀ s ∈ (d.initial w).pending, s.person ≠ l) ∧
  fresh d d.observed.person ∧ (∀ h, fresh d (d.forecast h).person ∧ (d.forecast h).person ≠ d.observed.person) ∧
  ∀ a, admissible d.initial d.observed a →
    (∀ v, fits (d.capacity v) (d.initial v).aboard (issue d.initial d.observed a v)) ∧
    ∀ h b, admissible (nextFleet d a) (d.forecast h) b →
      ∀ v, fits (d.capacity v) ((nextFleet d a v).aboard) (issue (nextFleet d a) (d.forecast h) b v)
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := domain
  feasible := fun d a => admissible d.initial d.observed a.current ∧
    ∀ h, admissible (nextFleet d a.current) (d.forecast h) (a.next h)
  observe := fun _ a => a
  value := fun d a => (∑ h, ((d.count h:ℝ)/(∑ j, (d.count j:ℝ))) *
      ∑ v, price d.alpha (d.speed v) (nextFleet d a.current v).position (nextFleet d a.current v).aboard
        (issue (nextFleet d a.current) (d.forecast h) (a.next h) v) 0) - ∑ v, d.oldCost v
  sense := .min

end
end WholeReference
