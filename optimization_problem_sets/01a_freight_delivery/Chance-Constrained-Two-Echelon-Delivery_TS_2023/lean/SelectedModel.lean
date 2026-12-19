import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace AgreedTourCount
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  depots : Nat
  satellites : Nat
  customers : Nat
  outcomes : Nat
abbrev D (p : Parameter) := Fin p.depots
abbrev S (p : Parameter) := Fin p.satellites
abbrev C (p : Parameter) := Fin p.customers
abbrev O (p : Parameter) := Fin p.outcomes
abbrev Node (p : Parameter) := Sum (D p) (Sum (S p) (C p))
abbrev Route (p : Parameter) := List (C p)
structure Tree (p : Parameter) where
  depot : D p
  calls : List (S p × Finset (Route p)) -- order between satellites, unordered routes at each
  deriving DecidableEq
structure Input (p : Parameter) where
  firstCapacity : Nat
  secondCapacity : Nat
  level : ℝ
  mass : O p → ℝ
  demand : O p → C p → Nat
  price : Finset (Node p) → ℝ -- keyed by the unordered pair
def theta {p : Parameter} (d : Input p) := d.firstCapacity/d.secondCapacity
def probability {p : Parameter} (d : Input p) (s : Finset (C p)) :=
  ∑ o, if (∑ i ∈ s, d.demand o i) ≤ d.secondCapacity then d.mass o else 0
def mean {p : Parameter} (d : Input p) (c : C p) := ∑ o, d.mass o*d.demand o c
def quantity {p : Parameter} (d : Input p) (s : Finset (C p)) := ∑ c ∈ s, mean d c
def succeeds {p : Parameter} (d : Input p) (q : ℝ) := ∃ s, quantity d s=q ∧ d.level ≤ probability d s
def scan {p : Parameter} (d : Input p) (q : ℝ) :=
  let total := quantity d Finset.univ
  (∃ k : Nat, q=total-k ∧ succeeds d q ∧ ∀ j : Nat, j<k → ¬succeeds d (total-j)) ∧
  ∀ s, q<quantity d s → probability d s<d.level
def ceiling (x : ℝ) (n : Nat) := x ≤ (n:ℝ) ∧ (n=0 ∨ (n:ℝ)-1 < x)
def consensus {p : Parameter} (d : Input p) (q : ℝ) (n : Nat) :=
  let den := (theta d:ℝ)*q
  ceiling (quantity d Finset.univ/den) n ∧ ∀ c, ceiling (p.customers*mean d c/den) n
def visits {p : Parameter} (t : Tree p) (c : C p) :=
  (t.calls.map fun stop => ∑ r ∈ stop.2, r.count c).sum
def valid {p : Parameter} (d : Input p) (t : Tree p) :=
  t.calls ≠ [] ∧ (t.calls.map Prod.fst).Nodup ∧ (t.calls.map fun stop => stop.2.card).sum ≤ theta d ∧
  (∀ c, visits t c ≤ 1) ∧
  ∀ stop ∈ t.calls, ∀ r ∈ stop.2, r ≠ [] ∧ r.Nodup ∧ d.level ≤ probability d r.toFinset
def edges {p : Parameter} (last : Node p) : Node p → List (Node p) → Finset (Finset (Node p))
  | v,[] => {{v,last}}
  | v,w::ws => insert {v,w} (edges last w ws)
def treeEdges {p : Parameter} (t : Tree p) : Finset (Finset (Node p)) :=
  let depot : Node p := Sum.inl t.depot
  let sat := fun s : S p => (Sum.inr (Sum.inl s) : Node p)
  let cust := fun c : C p => (Sum.inr (Sum.inr c) : Node p)
  edges depot depot (t.calls.map fun stop => sat stop.1) ∪
    t.calls.toFinset.biUnion (fun z => z.2.biUnion fun r => edges (sat z.1) (sat z.1) (r.map cust))
def treeCost {p : Parameter} (d : Input p) (t : Tree p) := ∑ e ∈ treeEdges t, d.price e
abbrev Plan (p : Parameter) := Finset (Tree p)
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun d => 0<p.depots ∧ 0<p.satellites ∧ 0<p.customers ∧ 0<d.secondCapacity ∧
    d.secondCapacity<d.firstCapacity ∧ 0 ≤ d.level ∧ d.level ≤ 1 ∧ (∑ o, d.mass o)=1 ∧ (∀ o, 0 < d.mass o) ∧
    (∀ e, e.card=2 → 0<d.price e) ∧ ∃ q n, 0<q ∧ scan d q ∧ consensus d q n
  feasible := fun d a => (∀ t ∈ a, valid d t) ∧ (∀ c, (∑ t ∈ a, visits t c)=1) ∧
    ∃ q n, 0<q ∧ scan d q ∧ consensus d q n ∧ n ≤ a.card
  observe := fun _ a => a
  value := fun d a => ∑ t ∈ a, treeCost d t
  sense := .min
theorem customerCoveredExactlyOnce {p : Parameter} {d : Input p} {a : Plan p} (h : (model p).feasible d a) (c : C p) :
    (∑ t ∈ a, visits t c)=1 := h.2.1 c

end
end AgreedTourCount
