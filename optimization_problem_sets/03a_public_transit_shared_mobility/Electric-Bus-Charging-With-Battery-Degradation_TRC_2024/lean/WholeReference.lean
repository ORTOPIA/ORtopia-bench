import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  depots : Nat
  types : Nat
  trips : Nat
  bands : Nat

abbrev Trip (p : Parameter) := Fin p.trips
abbrev Link (p : Parameter) := {a : Trip p × Trip p // a.1 < a.2}
abbrev TypeId (p : Parameter) := Fin p.types
abbrev Depot (p : Parameter) := Fin p.depots

structure Input (p : Parameter) where
  vehicles : Depot p → TypeId p → Nat
  battery : TypeId p → ℝ
  lowSoc : TypeId p → ℝ
  highSoc : TypeId p → ℝ
  startEnergy : Depot p → TypeId p → Trip p → ℝ
  tripEnergy : TypeId p → Trip p → ℝ
  deadEnergy : TypeId p → Link p → ℝ
  deadTime : Link p → ℝ
  forbidden : TypeId p → Link p → Bool
  beginTrip : Trip p → ℝ
  endTrip : Trip p → ℝ
  buffer : ℝ
  rate : ℝ
  relaxation : ℝ
  timeRelaxation : ℝ
  lower : Fin p.bands → ℝ
  upper : Fin p.bands → ℝ
  bandCost : Fin p.bands → ℝ
  fixed : TypeId p → ℝ
  electricity : ℝ

structure BandUse (p : Parameter) where
  amount : Fin p.bands → ℝ
  enabled : Fin p.bands → Bool

structure Operations (p : Parameter) where
  first : Trip p → Bool
  last : Trip p → Bool
  follow : Link p → Bool
  before : Trip p → ℝ
  after : Trip p → ℝ
  charge : Link p → ℝ
  duration : Link p → ℝ
  billed : Link p → ℝ

structure DepotPlan (p : Parameter) extends Operations p where
  serviceBand : Trip p → BandUse p
  startBand : Trip p → BandUse p
  chargeBand : Link p → BandUse p
  deadBand : Link p → BandUse p

abbrev Decision (p : Parameter) := Depot p → TypeId p → DepotPlan p
abbrev Plan (p : Parameter) := Depot p → TypeId p → Operations p
abbrev Value (_ : Parameter) := ℝ
def bit (b : Bool) : ℝ := if b then 1 else 0

def bandOk {p : Parameter} (d : Input p) (b : BandUse p) (q upper lower : ℝ) (active : Bool) : Prop :=
  (∑ h, b.amount h) = q ∧ ∀ h, 0 ≤ b.amount h ∧ b.amount h ≤ (d.upper h - d.lower h) * bit (b.enabled h) ∧
    b.amount h ≤ upper - d.lower h + 1 - bit (b.enabled h) ∧
    b.amount h ≤ d.upper h - lower + 1 - bit (b.enabled h) ∧ (b.enabled h = true → active = true)

def incoming {p : Parameter} (x : DepotPlan p) (i : Trip p) : ℝ :=
  bit (x.first i) + ∑ a : Link p, if a.val.2 = i then bit (x.follow a) else 0
def outgoing {p : Parameter} (x : DepotPlan p) (i : Trip p) : ℝ :=
  bit (x.last i) + ∑ a : Link p, if a.val.1 = i then bit (x.follow a) else 0

def tripOk {p : Parameter} (d : Input p) (w : Depot p) (k : TypeId p) (x : DepotPlan p) (i : Trip p) : Prop :=
  let cap := d.battery k
  let pre := x.before i
  let post := x.after i
  let a := bit (x.first i)
  let start := d.startEnergy w k i
  d.lowSoc k * cap ≤ pre ∧ pre ≤ d.highSoc k * cap ∧ d.lowSoc k * cap ≤ post ∧ post ≤ d.highSoc k * cap ∧
  incoming x i = outgoing x i ∧ pre - post = d.tripEnergy k i * outgoing x i ∧
  |(d.highSoc k * cap - pre) - start| ≤ d.relaxation * (1-a) ∧
  bandOk d (x.serviceBand i) ((pre-post)/cap) (pre/cap) (post/cap) true ∧
  bandOk d (x.startBand i) (a * start / cap) (d.highSoc k) (pre/cap) (x.first i)

def linkOk {p : Parameter} (d : Input p) (k : TypeId p) (x : DepotPlan p) (a : Link p) : Prop :=
  let cap := d.battery k
  let pre := x.before a.val.2
  let post := x.after a.val.1
  let dead := d.deadEnergy k a
  let selected := bit (x.follow a)
  let margin := d.relaxation * (1-selected)
  let q := x.charge a
  let t := x.duration a
  (d.forbidden k a = true → x.follow a = false) ∧
  d.beginTrip a.val.2 - d.endTrip a.val.1 - d.buffer - d.deadTime a - t ≥ d.timeRelaxation * (selected-1) ∧
  0 ≤ t ∧ 0 ≤ q ∧ q = d.rate * t ∧ q ≤ d.relaxation * selected ∧
  |pre-post-d.rate*t+selected*dead| ≤ margin ∧ |q-pre+post-selected*dead| ≤ margin ∧
  0 ≤ x.billed a ∧ x.billed a ≤ q ∧ q-margin ≤ x.billed a ∧
  bandOk d (x.chargeBand a) (q/cap) ((pre+dead)/cap) (post/cap) (x.follow a) ∧
  bandOk d (x.deadBand a) (selected*dead/cap) ((pre+dead)/cap) (pre/cap) (x.follow a)

def feasible {p : Parameter} (d : Input p) (x : Decision p) : Prop :=
  (∀ i, (∑ w, ∑ k, incoming (x w k) i) = 1) ∧
  ∀ w k, (∑ i, bit ((x w k).first i)) ≤ d.vehicles w k ∧ (∑ i, bit ((x w k).last i)) ≤ d.vehicles w k ∧
    (∀ i, tripOk d w k (x w k) i) ∧ (∀ a, linkOk d k (x w k) a)

def bandCost {p : Parameter} (d : Input p) (k : TypeId p) (b : BandUse p) :=
  d.battery k * ∑ h, d.bandCost h * b.amount h

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Decision p
  accepts := fun d => 0 < d.rate ∧ ∀ k, 0 < d.battery k
  feasible := feasible
  observe := fun _ x w k => (x w k).toOperations
  value := fun d x => ∑ w, ∑ k, (
    (∑ i, (d.fixed k * bit ((x w k).first i) + bandCost d k ((x w k).serviceBand i))) +
    ∑ a, (d.electricity * (x w k).billed a + bandCost d k ((x w k).chargeBand a) +
      bandCost d k ((x w k).deadBand a)))
  sense := .min

end
end WholeReference
