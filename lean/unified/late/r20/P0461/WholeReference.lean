import SelectedModel
import Mathlib.MeasureTheory.Integral.Bochner

namespace WholeReference
open MeasureTheory Classical
open scoped BigOperators
noncomputable section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

-- TwoWaveKitchen.model is retained as a separate historical specialization.
structure Parameter where
  foods : Nat
  chefs : Nat
  vehicles : Nat
  Id : Type
  Location : Type
  Sample : Type
  space : MeasurableSpace Sample
instance (p : Parameter) : MeasurableSpace p.Sample := p.space
abbrev Chef (p : Parameter) := Fin p.chefs
abbrev Vehicle (p : Parameter) := Fin p.vehicles
abbrev Food (p : Parameter) := Fin p.foods
structure Order (p : Parameter) where
  id : p.Id
  food : Food p
  placed : ℝ
  prep : ℝ
  location : p.Location
structure Trip (p : Parameter) where
  depart : Nat
  stops : List (Order p)
structure Schedule (p : Parameter) where
  -- Within a chef, the strictly ordered start instants determine the sequence.
  job : Order p → Option (Chef p × Nat)
  trips : Vehicle p → List (Trip p)
structure State (p : Parameter) where
  now : ℝ
  pending : Finset (Order p)
  prior : Schedule p
  back : Vehicle p → Option ℝ
abbrev Plan (p : Parameter) := State p → Schedule p
abbrev Value (_ : Parameter) := ℝ
structure Input (p : Parameter) where
  team : Chef p → Food p
  horizon : ℝ
  cutoff : ℝ
  capacity : Nat
  fresh : Food p → ℝ
  promise : ℝ
  drive : Option (Order p) → Option (Order p) → ℝ
  history : p.Sample → List (Order p)
  law : Measure p.Sample
  stateSpace : MeasurableSpace (State p)
  actionSpace : MeasurableSpace (Schedule p)
  twoWave : Bool
structure Witness (p : Parameter) where
  arrival : Order p → ℝ
  returned : Vehicle p → Nat → ℝ
  adjacent : Order p → Order p → Nat → Bool

variable {p : Parameter}
def initial (_ : Input p) : State p :=
  ⟨0, ∅, ⟨fun _ => none, fun _ => []⟩, fun _ => none⟩
def ready (s : State p) (v : Vehicle p) : ℝ := (s.back v).getD s.now
def grid (d : Input p) (lo : ℝ) (t : Nat) := 1 ≤ t ∧ lo ≤ (t : ℝ) ∧ (t : ℝ) ≤ d.horizon
def carries (x : Schedule p) (i : Order p) (v : Vehicle p) (t : Nat) : Prop :=
  ∃ r ∈ x.trips v, r.depart = t ∧ i ∈ r.stops
def bit (a : Prop) : ℝ := if a then 1 else 0
def allStops (xs : List (Trip p)) : List (Order p) := xs.bind Trip.stops
def afterLast (d : Input p) : List (Order p) → ℝ
  | [] => 0
  | [i] => d.drive (some i) none
  | i::j::xs => d.drive (some i) (some j) + afterLast d (j::xs)
def nextBack (d : Input p) (now old : ℝ) (xs : List (Trip p)) :=
  xs.foldl (fun acc r => if (r.depart : ℝ) < now then
      max acc ((r.depart : ℝ) + afterLast d r.stops) else acc) (max now old)
def advance (d : Input p) (s : State p) (x : Schedule p) (event : Option (Order p)) : State p :=
  let now := match event with | none => d.cutoff | some i => i.placed
  let new : Finset (Order p) := match event with | none => ∅ | some i => {i}
  let openOrders := new ∪ Finset.univ.biUnion (fun v : Vehicle p =>
    (allStops ((x.trips v).filter fun r => decide (now < (r.depart : ℝ)))).toFinset)
  let old : Schedule p :=
    ⟨fun i => if i ∈ openOrders ∧ i ∈ s.pending then x.job i else none,
     fun v => (x.trips v).filter fun r => decide (now ≤ (r.depart : ℝ))⟩
  ⟨now,openOrders,old,fun v => some (nextBack d now (ready s v) (x.trips v))⟩
def stage (d : Input p) (π : Plan p) (ω : p.Sample) : Nat → State p
  | 0 => initial d
  | k+1 => let s := stage d π ω k
           advance d s (π s) ((d.history ω).get? k)
def finalIndex (d : Input p) (ω : p.Sample) := (d.history ω).length + 1

def delay (d : Input p) (t : ℝ) : List (Order p) → ℝ
  | [] => 0
  | [i] => max 0 (t-i.placed-d.promise)
  | i::j::xs => max 0 (t-i.placed-d.promise) +
      delay d (t + d.drive (some i) (some j)) (j::xs)
def cost (d : Input p) (x : Schedule p) :=
  ∑ v : Vehicle p, ((x.trips v).map (fun r => delay d r.depart r.stops)).sum
def cumulative (d : Input p) (π : Plan p) (ω : p.Sample) : ℝ :=
  ∑ k ∈ Finset.range (finalIndex d ω+1),
    let s := stage d π ω k
    cost d (π s) - cost d s.prior

def physical (d : Input p) (s : State p) :=
  0 ≤ s.now ∧ s.now ≤ d.cutoff ∧
  (∀ v, s.now ≤ ready s v ∧ ready s v ≤ d.horizon) ∧
  (∀ i c t, s.prior.job i = some (c,t) → i ∈ s.pending ∧ grid d i.placed t) ∧
  (∀ v, ∀ r ∈ s.prior.trips v, grid d s.now r.depart)

def kitchen (d : Input p) (s : State p) (x : Schedule p) (w : Witness p) : Prop :=
  (∀ i, (x.job i).isSome = true ↔ i ∈ s.pending) ∧
  (∀ i c t, x.job i = some (c,t) →
    d.team c = i.food ∧ grid d i.placed t ∧
    ((t : ℝ) < s.now → s.prior.job i = some (c,t)) ∧
    (s.now ≤ (t : ℝ) → i.placed < (t : ℝ)) ∧
    (∀ v r, carries x i v r → (t : ℝ)+i.prep ≤ r) ∧
    w.arrival i - ((t : ℝ)+i.prep) ≤ d.fresh i.food) ∧
  (∀ i c t, s.prior.job i = some (c,t) → (t : ℝ) ≤ s.now → x.job i = some (c,t)) ∧
  (∀ i j c t, x.job i = some (c,t) → x.job j = some (c,t) → i=j) ∧
  (∀ i j c a b, x.job i = some (c,a) → x.job j = some (c,b) →
    a < b → (a : ℝ)+i.prep ≤ b) ∧
  (∀ c, ∀ i ∈ s.pending, d.team c = i.food →
    ∀ a b, grid d s.now a → grid d s.now b → a < b →
    (∑ j ∈ s.pending, if j.food = i.food ∧ x.job j = some (c,a) then (a : ℝ)+j.prep else 0) ≤
      (if x.job i = some (c,b) then (b : ℝ) else d.horizon))

def adjacentList (w : Witness p) (t : Nat) : List (Order p) → Prop
  | [] => True
  | [_] => True
  | i::j::xs => w.adjacent i j t = true ∧ adjacentList w t (j::xs)
def fleet (d : Input p) (s : State p) (x : Schedule p) (w : Witness p) (newEvent : Prop) : Prop :=
  (∀ v, (x.trips v).Pairwise (fun a b => a.depart < b.depart) ∧
    (allStops (x.trips v)).Nodup ∧
    ∀ r ∈ x.trips v, grid d (ready s v) r.depart ∧ r.stops ≠ [] ∧
       adjacentList w r.depart r.stops ∧
       (d.twoWave = true → d.cutoff ≤ (r.depart : ℝ)) ∧
       (∀ i ∈ r.stops, i ∈ s.pending ∧ i.placed ≤ (r.depart : ℝ) ∧
          (newEvent → i.placed < (r.depart : ℝ)))) ∧
  (∀ i ∈ s.pending, ∃! v, i ∈ allStops (x.trips v)) ∧
  (∀ i ∈ s.pending, s.now ≤ w.arrival i ∧ w.arrival i ≤ d.horizon) ∧
  (∀ v t, grid d s.now t →
    s.now ≤ w.returned v t ∧ w.returned v t ≤ d.horizon ∧
    (s.pending.filter (fun i => carries x i v t)).card ≤ d.capacity ∧
    (∑ i ∈ s.pending, bit (carries x i v t)) - 1 ≤
      ∑ i ∈ s.pending, ∑ j ∈ s.pending, bit (i ≠ j ∧ w.adjacent j i t = true) ∧
    (∀ i ∈ s.pending,
      let y := bit (carries x i v t)
      (t : ℝ)*y + d.drive none (some i) ≤ w.arrival i ∧
      w.arrival i+d.drive (some i) none - d.horizon*(1-y) ≤ w.returned v t ∧
      (∀ a, grid d s.now a → a < t → w.returned v a ≤ (t : ℝ)*y+d.horizon*(1-y)) ∧
      (∀ j ∈ s.pending, 2*bit (w.adjacent j i t = true) ≤ y + bit (carries x j v t)))) ∧
  (∀ t, grid d s.now t → ∀ i ∈ s.pending, ∀ j ∈ s.pending, i ≠ j →
    d.drive (some i) (some j) - d.horizon*(1-bit (w.adjacent i j t = true)) ≤ w.arrival j-w.arrival i)

def legal (d : Input p) : Prop :=
  IsProbabilityMeasure d.law ∧ 0 ≤ d.cutoff ∧ d.cutoff < d.horizon ∧
  (∀ a b, 0 ≤ d.drive a b) ∧
  (∀ ω, ((d.history ω).map Order.id).Nodup ∧
    (d.history ω).Pairwise (fun a b => a.placed ≤ b.placed) ∧
    ∀ i ∈ d.history ω, 0 ≤ i.placed ∧ i.placed ≤ d.cutoff ∧ 0 ≤ i.prep) ∧
  (d.twoWave = true → 1 < d.cutoff ∧ d.cutoff < 2 ∧
    ∀ ω, ∀ i ∈ d.history ω, 0 < i.placed ∧ i.placed < d.cutoff ∧ i.placed ≠ 1)
def firstWave (d : Input p) (ω : p.Sample) := (d.history ω).filter fun i => decide (i.placed < 1)
def common (d : Input p) (π : Plan p) : Prop :=
  d.twoWave = true → ∀ ω η, firstWave d ω = firstWave d η → ∀ i c,
    ((π (stage d π ω (finalIndex d ω))).job i = some (c,1) ↔
     (π (stage d π η (finalIndex d η))).job i = some (c,1))
def feasible (d : Input p) (π : Plan p) :=
  @Measurable (State p) (Schedule p) d.stateSpace d.actionSpace π ∧ common d π ∧
  (∀ᵐ ω ∂d.law, ∀ k, k ≤ finalIndex d ω →
    let s := stage d π ω k
    physical d s ∧ ∃ w, kitchen d s (π s) w ∧ fleet d s (π s) w (0 < k ∧ k < finalIndex d ω)) ∧
  Integrable (cumulative d π) d.law
def model (q : Parameter) : ModelJudge.Model (Input q) (Plan q) (Value q) where
  Raw := fun _ => Plan q
  accepts := legal
  feasible := feasible
  observe := fun _ π => π
  value := fun d π => ∫ ω, cumulative d π ω ∂d.law
  sense := .min
end
end WholeReference
