import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

/- Completed 16-station recovery model. Trains, stations and service lengths
are finite; queue and cost arithmetic are exact. A normal service before the
last recovery train need not have a reference departure time in the TeX. -/
open scoped Classical
abbrev Parameter := Unit
abbrev Station := Fin 16
abbrev Car := Fin 47
inductive Phase | initial | loop | regular deriving DecidableEq, Inhabited
structure Service where
  phase : Phase
  eta : ℝ
  headway : ℝ
  car : Car
  deriving Inhabited
abbrev Table := Bool → List Service
abbrev Train := Bool × Nat
abbrev Event := Train × Nat
structure Input (_ : Parameter) where
  interruption : ℝ
  duration : ℝ
  earliest : Bool → List ℝ
  disruptedCar : Bool → Nat → Car
  initialLocation : Car → Nat
  available : Car → ℝ
  running : Bool → Fin 15 → ℝ
  preparation : Bool → ℝ
  referenceEta : Bool → List ℝ
  minutes : Nat
  normalOD : Fin minutes → Bool → Station → Station → ℝ
  capacity : ℝ
  energy : Fin 15 → ℝ
  distance : Fin 15 → ℝ
  trainMass : ℝ
  passengerMass : ℝ
  energyPrice : ℝ
  distanceCost : ℝ
  timeCost : ℝ
  waitingCost : ℝ
  shortCost : ℝ
structure Plan (_ : Parameter) where
  timetable : Table
abbrev Value (_ : Parameter) := ℝ
private def trains (s : Table) : Finset Train :=
  Finset.univ.biUnion fun r : Bool => (Finset.range (s r).length).image (fun k => (r,k))
private def job (s : Table) (t : Train) : Service := (s t.1).getD t.2 default
private def path (s : Table) (t : Train) : List Nat :=
  let down := (List.range 10).reverse
  let up := (List.range 6).map (fun j => j+10)
  match (job s t).phase with
  | .initial => if t.1 then up else down
  | .loop => if t.1 then up.reverse++up else down.reverse++down
  | .regular => if t.1 then List.range 16 else (List.range 16).reverse
private def control (s : Table) (t : Train) : Nat :=
  match (job s t).phase with
  | .initial => 0
  | .loop => if t.1 then 6 else 10
  | .regular => if t.1 then 10 else 6
private def events (s : Table) : Finset Event :=
  (trains s).biUnion fun t => (Finset.range (path s t).length).image (fun j => (t,j))
private def site (s : Table) (t : Train) (j : Nat) := (path s t).getD j 0
private def leg (a b : Nat) : Fin 15 := ⟨min 14 (min a b), by omega⟩
private def travel {p : Parameter} (d : Input p) (s : Table) (t : Train) (j : Nat) : ℝ :=
  let a := site s t j
  let b := site s t (j+1)
  if a=b then 205 else d.running (decide (a<b)) (leg a b)+25
private def time {p : Parameter} (d : Input p) (s : Table) (e : Event) : ℝ :=
  (job s e.1).eta - (∑ l ∈ Finset.range (control s e.1), travel d s e.1 l) +
  ∑ l ∈ Finset.range e.2, travel d s e.1 l
private def direction (s : Table) (e : Event) :=
  if (job s e.1).phase = .loop ∧ e.2 < control s e.1 then !e.1.1 else e.1.1
private def refTable {p : Parameter} (d : Input p) : Table :=
  fun r => (d.referenceEta r).map (fun eta => ⟨.regular,eta,0,0⟩)
private def idStation (v : Nat) : Station := ⟨min 15 v,by omega⟩
private def samePlatform (s : Table) (e f : Event) :=
  direction s e = direction s f ∧ site s e.1 e.2 = site s f.1 f.2
private def recent {α : Type} (test : α → Prop) (atTime : α → ℝ) : Option α :=
  if h : ∃ a, test a ∧ ∀ b, test b → atTime b ≤ atTime a then some (Classical.choose h) else none
structure Trace where
  left : Event → Station → ℝ
  onboard : Event → Station → ℝ
private def prev {p : Parameter} (d : Input p) (s : Table) (start : ℝ) (e : Event) : Option Event :=
  recent (fun f => f ∈ events s ∧ samePlatform s e f ∧ start ≤ time d s f ∧ time d s f < time d s e) (time d s)
private def crosses (o v : Station) : Bool := (o.val < 10) != (v.val < 10)
-- Moments of piecewise-constant OD arrivals on [a,b]. With weight=true use
-- (b-u) as the weight, giving the exact queue-area contribution.
private def inflow {p : Parameter} (d : Input p) (normal weight : Bool) (r : Bool)
    (o v : Station) (a b : ℝ) : ℝ :=
  let slice := fun (l h : ℝ) => if l<h then
      (if weight then (h-l)*(b-(l+h)/2) else h-l) else 0
  ∑ n : Fin d.minutes,
    let lo := max a (60*(n.val : ℝ))
    let hi := min b (60*(n.val+1 : ℝ))
    let diverted := if !normal && crosses o v then
      slice (max lo d.interruption) (min hi (d.interruption+d.duration)) else 0
    d.normalOD n r o v/60*(slice lo hi-diverted)
private def waiting {p : Parameter} (d : Input p) (s : Table) (tr : Trace)
    (start : ℝ) (initial : Bool → Station → Station → ℝ) (normal area : Bool) (e : Event) (v : Station) : ℝ :=
  let r := direction s e
  let o := idStation (site s e.1 e.2)
  let pr := prev d s start e
  let a := (pr.map (time d s)).getD start
  let b := time d s e
  let left := (pr.map (fun f => tr.left f v)).getD (initial r o v)
  (if area then (b-a)*left else left)+inflow d normal area r o v a b
private def reachable (s : Table) (e : Event) (v : Station) : Prop :=
  let o := site s e.1 e.2
  (if direction s e then o<v.val else v.val<o) ∧
  (∃ j, e.2<j ∧ j<(path s e.1).length ∧ site s e.1 j=v.val) ∧
  ((job s e.1).phase = .loop → (v.val<10 ↔ o<10))
private def carried {p : Parameter} (d : Input p) (s : Table) (tr : Trace) (start : ℝ) (e : Event) (v : Station) : ℝ :=
  if e.2=0 ∨ v.val=site s e.1 e.2 ∨ time d s (e.1,e.2-1)<start then 0
  else tr.onboard (e.1,e.2-1) v
private def replay {p : Parameter} (d : Input p) (s : Table) (tr : Trace) (start : ℝ)
    (initial : Bool → Station → Station → ℝ) (normal : Bool) : Prop :=
  ∀ e ∈ events s, start ≤ time d s e →
    let before := waiting d s tr start initial normal false e
    let aboard := carried d s tr start e
    let count := ∑ v, if reachable s e v then before v else 0
    let share := if 0<count then min 1 ((d.capacity-∑ v, aboard v)/count) else 0
    (0 ≤ ∑ v, tr.onboard e v) ∧ (∑ v, tr.onboard e v) ≤ d.capacity ∧
    ∀ v, let boarding := if reachable s e v then share*before v else 0
         tr.left e v = before v-boarding ∧ 0 ≤ tr.left e v ∧
         tr.onboard e v = aboard v+boarding ∧ 0 ≤ tr.onboard e v
private def initialQueues {p : Parameter} (d : Input p) (tr : Trace)
    (r : Bool) (o v : Station) : ℝ :=
  let s := refTable d
  let prevEvent := recent (fun f => f ∈ events s ∧ direction s f=r ∧ site s f.1 f.2=o.val ∧
                            0 ≤ time d s f ∧ time d s f ≤ d.interruption) (time d s)
  (prevEvent.map (fun f => tr.left f v)).getD 0 +
    inflow d true false r o v ((prevEvent.map (time d s)).getD 0) d.interruption

private def rules {p : Parameter} (d : Input p) (s : Table) : Prop :=
  (∀ r, (d.earliest r).length < (s r).length) ∧
  (∀ t ∈ trains s, let a := job s t
    let bars := d.earliest t.1
    let previous := if t.2=0 then d.interruption-100 else (job s (t.1,t.2-1)).eta
    a.eta=previous+a.headway ∧ (∃ n : Fin 9, a.headway = 100+50*(n.val : ℝ)) ∧
    (if t.2<bars.length then
       a.phase = .initial ∧ a.car=d.disruptedCar t.1 t.2 ∧ a.eta ≥ bars.getD t.2 0 +205 ∧
       (0<t.2 → a.eta ≥ bars.getD (t.2-1) 0+385) ∧
       a.eta ≤ bars.getD (bars.length-1) 0+705-100*((bars.length-t.2 : Nat) : ℝ)
     else if a.eta-205<d.interruption+d.duration then a.phase = .loop ∧ 180 ≤ a.headway
     else a.phase = .regular)) ∧
  (∀ t ∈ trains s, ∀ u ∈ trains s, t.1=u.1 → t.2<u.2 →
    (job s t).phase ≠ .regular → (job s u).phase ≠ .regular → (job s t).eta-25 ≤ (job s u).eta-205) ∧
  (∀ e ∈ events s, d.interruption ≤ time d s e ∧
    (e.2+1 < (path s e.1).length → min (site s e.1 e.2) (site s e.1 (e.2+1)) = 9 →
      max (site s e.1 e.2) (site s e.1 (e.2+1)) = 10 → d.interruption+d.duration ≤ time d s e)) ∧
  ∀ e ∈ events s, ∀ f ∈ events s, e ≠ f → samePlatform s e f → 100 ≤ |time d s e-time d s f|

private def finish (s : Table) (t : Train) := (t,(path s t).length-1)
private def vehicle {p : Parameter} (d : Input p) (s : Table) (rank : Train → Nat) : Prop :=
  (∀ t ∈ trains s, ∀ u ∈ trains s, t ≠ u → rank t ≠ rank u) ∧
  (∀ t ∈ trains s, ∀ u ∈ trains s, time d s (t,0)<time d s (u,0) → rank t<rank u) ∧
  ∀ t ∈ trains s,
    let previous := fun (c : Car) => recent (fun u => u ∈ trains s ∧ rank u < rank t ∧ (job s u).car=c)
                                              (fun u => (rank u : ℝ))
    let location := fun c => ((previous c).map (fun u => site s u (finish s u).2)).getD (d.initialLocation c)
    let ready := fun c => ((previous c).map (fun u => time d s (finish s u)+d.preparation (decide (0<site s u (finish s u).2)))).getD (d.available c)
    let car := (job s t).car
    location car=site s t 0 ∧ ready car ≤ time d s (t,0) ∧
    ((job s t).phase ≠ .initial → ∀ c, location c = site s t 0 → ready car ≤ ready c)
private def terminal {p : Parameter} (d : Input p) (s : Table) (tr base : Trace) : Prop :=
  (∀ t ∈ trains s, ∀ v, tr.onboard (finish s t) v=0) ∧
  ∀ r : Bool, let t := (r,(s r).length-1)
    (job s t).phase = .regular ∧ ∃ j, j < (d.referenceEta r).length ∧
      (job s t).eta = (d.referenceEta r).getD j 0 ∧
      ∀ l, l < (path s t).length → (∑ v, tr.left (t,l) v) ≤ ∑ v, base.left ((r,j),l) v
private def cost {p : Parameter} (d : Input p) (s : Table) (tr base : Trace) : ℝ :=
  let w := ∑ e ∈ events s, ∑ v, waiting d s tr d.interruption (initialQueues d base) false true e v
  let motion := ∑ e ∈ events s, if e.2+1 < (path s e.1).length ∧ site s e.1 e.2 ≠ site s e.1 (e.2+1) then
    let sectionId := leg (site s e.1 e.2) (site s e.1 (e.2+1))
    d.energyPrice*d.energy sectionId*(d.trainMass+d.passengerMass*∑ v, tr.onboard e v) +
      d.distanceCost*d.distance sectionId + d.timeCost*(time d s (e.1,e.2+1)-time d s e)
    else 0
  d.waitingCost*w/3600+motion+∑ t ∈ trains s, if (job s t).phase ≠ .regular then d.shortCost else 0
structure Run (p : Parameter) where
  plan : Plan p
  rank : Train → Nat
  actual : Trace
  normal : Trace

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Run p
  accepts := fun d => 0 ≤ d.interruption ∧ 0 < d.duration ∧ 0 < d.capacity ∧
    (d.referenceEta false).length=171 ∧ (d.referenceEta true).length=180 ∧
    (∀ r, (d.referenceEta r).Pairwise (· < ·) ∧ 0 ≤ d.preparation r) ∧
    (∀ i, 0 < d.running true i ∧ 0 < d.running false i ∧ 0 ≤ d.distance i ∧ 0 ≤ d.energy i) ∧
    (∀ c, d.initialLocation c<16) ∧
    (∀ r j, j<(d.earliest r).length → d.initialLocation (d.disruptedCar r j)=(if r then 10 else 9)) ∧
    (∀ r j r' j', j<(d.earliest r).length → j'<(d.earliest r').length →
       d.disruptedCar r j = d.disruptedCar r' j' → r = r' ∧ j=j') ∧
    (∀ n r o v, (if r then v ≤ o else o ≤ v) → d.normalOD n r o v=0) ∧
    (∀ n r o v, 0 ≤ d.normalOD n r o v)
  feasible := fun d v => let s := v.plan.timetable
    rules d s ∧ vehicle d s v.rank ∧ replay d (refTable d) v.normal 0 (fun _ _ _ => 0) true ∧
    replay d s v.actual d.interruption (initialQueues d v.normal) false ∧ terminal d s v.actual v.normal
  observe := fun _ v => v.plan
  value := fun d v => -cost d v.plan.timetable v.actual v.normal
  sense := .max
end
end WholeReference
