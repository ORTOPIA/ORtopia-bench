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
abbrev Point := ℝ × ℝ
structure Call (p : Parameter) where
  person : Person p
  origin : Point
  destination : Point
structure Stop (p : Parameter) where
  person : Person p
  pickup : Bool
  position : Point
structure Anchor (p : Parameter) where
  position : Point
  aboard : Finset (Person p)
  pending : List (Stop p)
structure Input (p : Parameter) where
  initial : V p → Anchor p
  clock : ℝ
  travel : V p → List (Stop p) → Nat → Point → Stop p → ℝ → ℝ
  service : V p → List (Stop p) → Nat → Stop p → ℝ → ℝ
  moving : V p → List (Stop p) → Nat → Point → Stop p → ℝ → ℝ → Point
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
def issue {p : Parameter} (fleet : V p → Anchor p) (c : Call p) (a : Action p) (v : V p) : List (Stop p) :=
  let prior := (fleet v).pending
  if v ≠ a.vehicle then prior else
    let first := prior.take (a.pickup-1) ++ [⟨c.person,true,c.origin⟩] ++ prior.drop (a.pickup-1)
    first.take (a.delivery-1) ++ [⟨c.person,false,c.destination⟩] ++ first.drop (a.delivery-1)
def admissible {p : Parameter} (fleet : V p → Anchor p) (c : Call p) (a : Action p) :=
  1 ≤ a.pickup ∧ a.pickup < a.delivery ∧ a.delivery ≤ (fleet a.vehicle).pending.length+2 ∧
    ∀ v, legal (fleet v).aboard (issue fleet c a v)
def timing {p : Parameter} (d : Input p) (v : V p) (z : List (Stop p))
    (i : Nat) (pos : Point) (s : Stop p) (start : ℝ) :=
  let drive := d.travel v z i pos s start
  (drive, d.service v z i s (start+drive))
def advance {p : Parameter} (strict : Bool) (d : Input p) (v : V p) (z : List (Stop p)) :
    Nat → Point → Finset (Person p) → List (Stop p) → ℝ → ℝ → Anchor p
  | _,pos,board,[],_,_ => ⟨pos,board,[]⟩
  | i,pos,board,s::rest,start,elapsed =>
    let span := timing d v z i pos s start
    let leg := span.1 + span.2
    if (if strict then leg < elapsed else leg ≤ elapsed) then
      advance strict d v z (i+1) s.position (update board s) rest (start+leg) (elapsed-leg)
    else
      let here := if elapsed < span.1 then d.moving v z i pos s start elapsed
                  else if strict && decide (leg=0) then pos else s.position
      ⟨here,board,s::rest⟩
def nextFleet {p : Parameter} (strict : Bool) (d : Input p) (a : Action p) (v : V p) :=
  let b := d.initial v
  let z := issue d.initial d.observed a v
  advance strict d v z 1 b.position b.aboard z d.clock d.forecastInterval
def price {p : Parameter} (d : Input p) (v : V p) (z : List (Stop p)) (start : ℝ) :
    Nat → Point → Finset (Person p) → List (Stop p) → ℝ → ℝ
  | _,_,_,[],_ => 0
  | i,pos,board,s::rest,elapsed =>
    let span := timing d v z i pos s (start+elapsed)
    let leg := span.1 + span.2
    let leave := elapsed+leg
    ((board.card:ℝ)+1)*leg+(if s.pickup then d.alpha*leave else 0)+
      price d v z start (i+1) s.position (update board s) rest leave
def fresh {p : Parameter} (d : Input p) (l : Person p) :=
  ∀ v, l ∉ (d.initial v).aboard ∧ ∀ s ∈ (d.initial v).pending, s.person ≠ l
def domain {p : Parameter} (d : Input p) : Prop :=
  0 < p.vehicles ∧ 0 < (∑ h, d.count h) ∧ 0 ≤ d.forecastInterval ∧
  (∀ v, legal (d.initial v).aboard (d.initial v).pending ∧
    ∀ l b, ((d.initial v).pending.filter fun s => s.person == l && s.pickup == b).length ≤ 1) ∧
  (∀ v z i pos s t, let a := timing d v z i pos s t
                    0 ≤ a.1 ∧ 0 ≤ a.2 ∧ (0 < a.1 → d.moving v z i pos s t 0 = pos)) ∧
  (∀ v w, v ≠ w → ∀ l, (l ∈ (d.initial v).aboard ∨ ∃ s ∈ (d.initial v).pending, s.person=l) →
    l ∉ (d.initial w).aboard ∧ ∀ s ∈ (d.initial w).pending, s.person ≠ l) ∧
  fresh d d.observed.person ∧ (∀ h, fresh d (d.forecast h).person ∧ (d.forecast h).person ≠ d.observed.person)
def fullCost {p : Parameter} (d : Input p) (f : V p → Anchor p) (c : Call p) (a : Action p) (start : ℝ) :=
  ∑ v, let z := issue f c a v
       price d v z start 1 (f v).position (f v).aboard z 0
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := domain
  feasible := fun d a => admissible d.initial d.observed a.current ∧
    ∀ h, admissible (nextFleet false d a.current) (d.forecast h) (a.next h)
  observe := fun _ a => a
  value := fun d a =>
    let first := fullCost d d.initial d.observed a.current d.clock
    first - (∑ v, d.oldCost v) + ∑ h, ((d.count h:ℝ)/(∑ j, (d.count j:ℝ))) *
      (fullCost d (nextFleet false d a.current) (d.forecast h) (a.next h) (d.clock+d.forecastInterval) - first)
  sense := .min

end
end WholeReference
