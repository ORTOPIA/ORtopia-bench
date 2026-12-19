import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  customers : Nat
  vehicles : Nat
  outcomes : Nat
  updates : Nat
  bound : Fin customers → Nat
abbrev C (p : Parameter) := Fin p.customers
abbrev V (p : Parameter) := Fin p.vehicles
abbrev O (p : Parameter) := Fin p.outcomes
abbrev U (p : Parameter) := Fin p.updates
abbrev A (p : Parameter) (c : C p) := Fin (p.bound c + 1)
abbrev State (p : Parameter) := C p → Bool -- false denotes empty, true denotes full
structure Tariff where
  initial : ℝ
  knots : List (ℝ × ℝ)
  tailSlope : ℝ
def interpolate (tail x : ℝ) : ℝ → ℝ → List (ℝ × ℝ) → ℝ
  | l,y,[] => y+tail*(x-l)
  | l,y,(u,z)::rest => if x ≤ u then y+(z-y)*(x-l)/(u-l) else interpolate tail x u z rest
def tariff (f : Tariff) (x : ℝ) := interpolate f.tailSlope x 0 f.initial f.knots
def ordered (f : Tariff) := (0::f.knots.map Prod.fst).Pairwise (· < ·)
structure Itinerary (p : Parameter) where
  visits : C p → V p → Nat
  quantity : C p → V p → ℝ
abbrev Policy (p : Parameter) := State p → Itinerary p
structure Input (p : Parameter) where
  storage : C p → ℝ
  tripTime : C p → ℝ
  vehicleCapacity : ℝ
  work : ℝ
  day : ℝ
  demand : O p → C p → ℝ
  prob : O p → ℝ
  discount : ℝ
  deliveryReward : C p → Tariff
  holding : C p → Tariff
  shortage : C p → Tariff
  visitCost : C p → ℝ
  initial : State p
  policy : Policy p
  simLength : U p → Nat
  priorWeight : C p → Bool → ℝ
  prior : (c : C p) → Bool → A p c → ℝ
def stock {p : Parameter} (d : Input p) (c : C p) (b : Bool) := if b then d.storage c else 0
def count {p : Parameter} (a : Itinerary p) (c : C p) := ∑ v, a.visits c v
def total {p : Parameter} (a : Itinerary p) (c : C p) := ∑ v, a.quantity c v
def allowed {p : Parameter} (d : Input p) (s : State p) (a : Itinerary p) :=
  (∀ v, (∑ c, d.tripTime c*a.visits c v) ≤ d.work) ∧
  (∀ c v, 0 ≤ a.quantity c v ∧ a.quantity c v ≤ d.vehicleCapacity*a.visits c v) ∧
  ∀ c, stock d c (s c)+total a c ≤ d.storage c
def immediate {p : Parameter} (d : Input p) (joint : Bool) (c : C p) (s : Bool) (visits : Nat) (q : ℝ) :=
  let x := stock d c s
  tariff (d.deliveryReward c) q - d.visitCost c*visits - tariff (d.holding c) (if joint then x+q else x) -
    ∑ o, d.prob o*tariff (d.shortage c) (max 0 (d.demand o c-x-q))
def closing {p : Parameter} (d : Input p) (s : State p) (a : Itinerary p) (o : O p) : State p :=
  fun c => decide (d.storage c ≤ max 0 (stock d c (s c)+total a c-d.demand o c))
abbrev Table (p : Parameter) := (c : C p) → Bool → A p c → ℝ
abbrev Allocation (p : Parameter) := (c : C p) → A p c
structure Iteration (p : Parameter) where
  customer : Table p
  continuation : State p → ℝ
  improved : Policy p
abbrev Plan (p : Parameter) := U p → Iteration p
abbrev Value (p : Parameter) := U p → State p → ℝ
def emptyState (p : Parameter) : State p := fun _ => false
-- Feasible deliveries plus every support point's demand leave zero stock.
-- Reset the initial pseudo-counts at each simulation and count observations in
-- the fixed-policy trajectory, first the given inventory and then all-empty.
def estimate {p : Parameter} (d : Input p) (policy : Policy p) (u : U p) (c : C p) (b : Bool) (k : A p c) :=
  let seen := fun t : Nat => if t=0 then d.initial else emptyState p
  let days := (Finset.range (d.simLength u)).filter fun t => seen t c = b
  let hits := days.filter fun t => count (policy (seen t)) c = k.val
  (d.priorWeight c b*d.prior c b k + hits.card)/(d.priorWeight c b + days.card)
def localOK {p : Parameter} (d : Input p) (c : C p) (s : Bool) (k : A p c) (n : Nat) (q : ℝ) :=
  n ≤ k.val ∧ 0 ≤ q ∧ q ≤ d.vehicleCapacity*n ∧ q+stock d c s ≤ d.storage c
def customerValues {p : Parameter} (d : Input p) (policy : Policy p) (u : U p) (v : Table p) :=
  ∀ c s k,
    let next := d.discount * ∑ l, estimate d policy u c false l*v c false l
    (∀ n q, localOK d c s k n q → immediate d false c s n q+next ≤ v c s k) ∧
    ∃ n q, localOK d c s k n q ∧ v c s k=immediate d false c s n q+next
def allocationOK {p : Parameter} (d : Input p) (a : Allocation p) :=
  (∑ c, d.tripTime c*(a c).val) ≤ p.vehicles*d.work
def allocationValue {p : Parameter} (v : Table p) (s : State p) (a : Allocation p) := ∑ c, v c (s c) (a c)
def lexKey {p : Parameter} (a : Itinerary p) : List ℝ :=
  let ns := (List.finRange p.customers).bind fun c => (List.finRange p.vehicles).map fun v => (a.visits c v:ℝ)
  ns ++ (List.finRange p.customers).bind fun c => (List.finRange p.vehicles).map fun v => a.quantity c v
def gain {p : Parameter} (d : Input p) (z : State p → ℝ) (s : State p) (a : Itinerary p) :=
  (∑ c, immediate d true c (s c) (count a c) (total a c)) + d.discount*∑ o, d.prob o*z (closing d s a o)
def improvedOK {p : Parameter} (d : Input p) (z : State p → ℝ) (s : State p) (a : Itinerary p) :=
  allowed d s a ∧ ∀ alt, allowed d s alt → gain d z s alt ≤ gain d z s a ∧
    (gain d z s alt=gain d z s a → lexKey a=lexKey alt ∨ List.Lex (· < ·) (lexKey a) (lexKey alt))
def step {p : Parameter} (d : Input p) (policy : Policy p) (u : U p) (a : Iteration p) :=
  customerValues d policy u a.customer ∧ ∀ s,
    (∀ h, allocationOK d h → allocationValue a.customer s h ≤ a.continuation s) ∧
    (∃ h, allocationOK d h ∧ allocationValue a.customer s h=a.continuation s) ∧
    improvedOK d a.continuation s (a.improved s)
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => 0<p.customers ∧ 0<p.vehicles ∧ 0<p.updates ∧ 1<p.outcomes ∧
    0<d.vehicleCapacity ∧ 0<d.work ∧ d.work<d.day ∧ 0 ≤ d.discount ∧ d.discount<1 ∧
    (∀ o, 0<d.prob o) ∧ (∑ o, d.prob o)=1 ∧ Function.Injective d.demand ∧
    (∀ c, 0<d.storage c ∧ 0<d.tripTime c ∧ d.tripTime c ≤ d.work ∧
      (p.bound c:ℝ)*d.tripTime c ≤ p.vehicles*d.work ∧ p.vehicles*d.work < ((p.bound c:ℝ)+1)*d.tripTime c ∧
      (∀ o, d.storage c ≤ d.demand o c) ∧ ordered (d.deliveryReward c) ∧ ordered (d.holding c) ∧ ordered (d.shortage c) ∧
      ∀ s, 0<d.priorWeight c s ∧ (∀ k, 0<d.prior c s k) ∧ (∑ k, d.prior c s k)=1) ∧
    (∀ u, 0<d.simLength u) ∧ ∀ s, allowed d s (d.policy s)
  feasible := fun d a => ∀ u, step d (if u.val=0 then d.policy else (a ⟨u.val-1,by omega⟩).improved) u (a u)
  observe := fun _ a => a
  value := fun d a u s => gain d (a u).continuation s ((a u).improved s)
  sense := .max

end
end WholeReference
