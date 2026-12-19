import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  routes : Nat
  sites : Nat
  buses : Nat
  chargers : Nat
  plants : Nat
  scenarios : Nat
abbrev Route (p : Parameter) := Fin p.routes
abbrev Site (p : Parameter) := Fin p.sites
abbrev Bus (p : Parameter) := Fin p.buses
abbrev Charger (p : Parameter) := Fin p.chargers
abbrev Plant (p : Parameter) := Fin p.plants
abbrev Scen (p : Parameter) := Fin p.scenarios
structure Input (p : Parameter) where
  electric : Route p → Finset (Bus p)
  conventional : Route p → Finset (Bus p)
  oldBus : Bus p → Bool
  oldType : Bus p → Charger p
  charger : Bus p → Finset (Charger p)
  onRoute : Route p → Finset (Site p)
  eligibleRoutes : Site p → Charger p → Finset (Route p)
  eligibleBuses : Route p → Charger p → Finset (Bus p)
  alternatives : Route p → Bus p → Charger p → Finset (Scen p)
  stops : Route p → Bus p → Charger p → Scen p → Finset (Site p)
  required : Route p → Bus p → Charger p → Scen p → Nat
  depot : Site p → Bool
  existingSite : Site p → Bool
  existingPlant : Plant p → Bool
  powerSites : Site p → Finset (Plant p)
  oldLinks : Site p → Finset (Plant p)
  oldPlugs : Site p → Charger p → Nat
  oldPoints : Site p → Charger p → Nat
  maxPoints : Site p → Nat
  plugsPerPoint : Charger p → Nat
  busLimit : Route p → Bus p → Nat
  oldFleet : Route p → Bus p → Nat
  oldConventional : Route p → Bus p → Nat
  oldUsing : Route p → Bus p → Charger p → Nat
  busCapacity : Bus p → ℝ
  demand : Route p → ℝ
  target : Route p → ℝ
  cycle : Route p → ℝ
  lowInterval : Route p → ℝ
  highInterval : Route p → ℝ
  chargeTime : Site p → Bus p → Charger p → ℝ
  timeLimit : Site p → Route p → Charger p → ℝ
  existingTime : Site p → Route p → Charger p → ℝ
  plugPower : Charger p → ℝ
  supply : Plant p → ℝ
  siteCapital : Site p → ℝ
  siteOperating : Site p → ℝ
  pointCapital : Charger p → ℝ
  pointOperating : Charger p → ℝ
  busCapital : Bus p → ℝ
  busOperating : Route p → Bus p → ℝ
  stationCost : ℝ
  capitalBudget : ℝ
  operatingBudget : ℝ
  linkCost : Plant p → Site p → ℝ

structure Plan (p : Parameter) where
  buses : Route p → Bus p → Charger p → Nat
  remaining : Route p → Bus p → Nat
  opened : Site p → Bool
  plugs : Site p → Charger p → Nat
  points : Site p → Charger p → Nat
  station : Plant p → Bool
  link : Plant p → Site p → Bool
  passenger : Route p → ℝ
structure Decision (p : Parameter) extends Plan p where
  scenario : Route p → Bus p → Charger p → Scen p → Bool
  callAt : Site p → Route p → Bus p → Charger p → Scen p → Bool
  siteUse : Site p → Route p → Bus p → Charger p → Bool
  routePlugs : Site p → Route p → Charger p → Nat
  byTime : Site p → Route p → Charger p → Nat
  byBus : Site p → Route p → Charger p → Nat
  useTime : Site p → Route p → Charger p → Bool
  pickOld : Site p → Route p → Charger p → Bool
  pickBus : Site p → Route p → Bus p → Charger p → Bool

abbrev Value (_ : Parameter) := ℝ
def bit (b : Bool) : ℝ := if b then 1 else 0
def enabled {p : Parameter} (d : Input p) (x : Plan p) (r : Route p) : Bool :=
  decide (∃ b ∈ d.electric r, ∃ c ∈ d.charger b, 0 < x.buses r b c)
def conventionalSeats {p : Parameter} (d : Input p) (x : Plan p) (r : Route p) : ℝ :=
  ∑ b ∈ d.conventional r, d.busCapacity b * x.remaining r b

def routeData {p : Parameter} (d : Input p) (x : Decision p) : Prop :=
  (∀ r b c, (b ∉ d.electric r ∨ c ∉ d.charger b → x.buses r b c = 0) ∧
    x.buses r b c ≤ d.busLimit r b ∧ (0 < x.buses r b c →
      (d.oldBus b = true → c = d.oldType b) ∧ ∃ s ∈ d.alternatives r b c, x.scenario r b c s = true)) ∧
  (∀ r b c e, 0 < x.buses r b c → 0 < x.buses r b e → c=e) ∧
  (∀ b r s c e, d.oldBus b = false → 0 < x.buses r b c → 0 < x.buses s b e → c=e) ∧
  ∀ r, let activeRoute := bit (enabled d x.toPlan r)
       let seats := ∑ b ∈ d.electric r, d.busCapacity b*(∑ c ∈ d.charger b, (x.buses r b c : ℝ))
       let fleet := (∑ b ∈ d.electric r, ((∑ c ∈ d.charger b, (x.buses r b c : ℝ)) + d.oldFleet r b)) +
                      ∑ b ∈ d.conventional r, (x.remaining r b : ℝ)
       (∀ b, x.remaining r b ≤ d.oldConventional r b ∧ (b ∉ d.conventional r → x.remaining r b = 0)) ∧
       d.target r*activeRoute ≤ seats+conventionalSeats d x.toPlan r ∧
       0 ≤ x.passenger r ∧ x.passenger r ≤ d.demand r ∧ x.passenger r ≤ seats ∧ x.passenger r ≤ d.target r * activeRoute ∧
       d.lowInterval r*fleet ≤ d.cycle r*activeRoute ∧ d.cycle r*activeRoute ≤ d.highInterval r*fleet

def schemes {p : Parameter} (d : Input p) (x : Decision p) : Prop :=
  ∀ r b, b ∈ d.electric r → ∀ c ∈ d.charger b,
    (∀ j ∈ d.onRoute r, bit (x.siteUse j r b c) =
      ∑ s ∈ d.alternatives r b c, bit (x.callAt j r b c s)) ∧
    ∀ s ∈ d.alternatives r b c,
      (∀ j ∈ d.onRoute r, j ∉ d.stops r b c s → x.callAt j r b c s = false) ∧
      (∑ j ∈ d.stops r b c s, bit (x.callAt j r b c s)) = d.required r b c s * bit (x.scenario r b c s)

def counts {p : Parameter} (d : Input p) (x : Decision p) (j : Site p) (r : Route p) (c : Charger p) : Prop :=
  let t : ℝ := x.byTime j r c
  let bCount : ℝ := x.byBus j r c
  let plugs : ℝ := x.routePlugs j r c
  let m : ℝ := (d.maxPoints j : ℝ)*d.plugsPerPoint c
  let bound := d.timeLimit j r c
  let bs := d.eligibleBuses r c
  (j ∈ d.onRoute r → t ≤ bound ∧ bCount ≤ ∑ b ∈ d.electric r, ((d.busLimit r b : ℝ)+d.oldFleet r b)) ∧
  (j ∈ d.onRoute r → plugs ≤ min m bound) ∧
  (d.depot j = false → r ∈ d.eligibleRoutes j c →
    x.byBus j r c = ∑ b ∈ bs, (x.buses r b c + d.oldUsing r b c) ∧
    plugs ≤ t ∧ plugs ≤ bCount ∧ t-m*(1-bit (x.useTime j r c)) ≤ plugs ∧ bCount-m*bit (x.useTime j r c) ≤ plugs ∧
    bit (x.pickOld j r c) + (∑ b ∈ bs, bit (x.pickBus j r b c)) = 1 ∧
    ∀ b ∈ bs, let need := d.chargeTime j b c * bit (x.siteUse j r b c) / d.lowInterval r
              need ≤ t ∧ t ≤ need + bound*(1-bit (x.pickBus j r b c)) ∧
              d.existingTime j r c ≤ t ∧ t ≤ d.existingTime j r c + bound*(1-bit (x.pickOld j r c)))

def infrastructure {p : Parameter} (d : Input p) (x : Decision p) : Prop :=
  (∀ j, let points := ∑ c, (x.points j c + d.oldPoints j c)
        points ≤ d.maxPoints j ∧ (d.existingSite j = false → (x.opened j = true ↔ 0 < points)) ∧
        (∑ c, ((x.plugs j c : ℝ) + d.oldPlugs j c)*d.plugPower c) ≤
           ∑ t ∈ d.powerSites j, d.supply t * bit (x.station t)) ∧
  (∀ t, bit (x.station t) = ∑ j, bit (x.link t j)) ∧
  (∀ t, d.existingPlant t = true → x.station t = true) ∧
  (∀ j, d.existingSite j = true → ∀ t ∈ d.oldLinks j, x.link t j = true) ∧
  ∀ j c, (d.depot j = false →
    x.plugs j c = (∑ r ∈ d.eligibleRoutes j c, x.routePlugs j r c) - d.oldPlugs j c ∧
    x.plugs j c + d.oldPlugs j c ≤ d.maxPoints j * d.plugsPerPoint c ∧
    x.points j c + d.oldPoints j c ≤ d.maxPoints j ∧
    x.plugs j c + d.oldPlugs j c ≤ (x.points j c + d.oldPoints j c) * d.plugsPerPoint c) ∧
    (d.depot j = true → x.points j c ≤ 1) ∧
    (d.depot j = true → d.existingSite j = false →
      let active := decide (∃ r ∈ d.eligibleRoutes j c, enabled d x.toPlan r = true)
      bit active ≤ x.points j c ∧ d.plugsPerPoint c * bit active ≤ x.plugs j c ∧
      x.plugs j c + d.oldPlugs j c ≤ d.plugsPerPoint c)

def sumNewStations {p : Parameter} (d : Input p) (x : Plan p) : ℝ :=
  ∑ t, if d.existingPlant t then 0 else bit (x.station t)
def budgets {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∑ j, (d.siteCapital j*bit (x.opened j) + ∑ c, d.pointCapital c * x.points j c)) +
  (∑ r, ∑ b ∈ d.electric r, d.busCapital b * (∑ c ∈ d.charger b, (x.buses r b c : ℝ))) +
  d.stationCost * sumNewStations d x +
  (∑ t, ∑ j, if d.existingPlant t = false ∧ d.existingSite j = false then d.linkCost t j*bit (x.link t j) else 0) ≤ d.capitalBudget ∧
  (∑ j, (d.siteOperating j*bit (x.opened j) + ∑ c, d.pointOperating c * x.points j c)) +
  (∑ r, ∑ b ∈ d.electric r, d.busOperating r b) ≤ d.operatingBudget

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Decision p
  accepts := fun d => 0 < p.sites ∧ 0 < p.plants ∧ 0 < (∑ c, d.plugsPerPoint c) ∧
    (∀ c, 0 < d.plugsPerPoint c) ∧ 0 < (∑ j, d.maxPoints j) ∧ (∀ r, 0 < d.demand r ∧ 0 < d.lowInterval r) ∧
    (∀ r b c s, s ∈ d.alternatives r b c → d.stops r b c s ⊆ d.onRoute r) ∧
    (∀ j c r, r ∈ d.eligibleRoutes j c → j ∈ d.onRoute r) ∧
    (∀ r c b, b ∈ d.eligibleBuses r c → b ∈ d.electric r ∧ c ∈ d.charger b)
  feasible := fun d x => routeData d x ∧ schemes d x ∧ infrastructure d x ∧ (∀ j r c, counts d x j r c) ∧ budgets d x.toPlan
  observe := fun _ x => x.toPlan
  value := fun d x => (∑ r, (x.passenger r-conventionalSeats d x.toPlan r/d.demand r)) -
    (∑ j, ∑ c, (x.plugs j c : ℝ))/((p.sites : ℝ)*(∑ c, (d.plugsPerPoint c : ℝ))) -
    (∑ j, ∑ c, (x.points j c : ℝ))/(∑ j, (d.maxPoints j : ℝ)) - sumNewStations d x.toPlan/p.plants -
    (∑ j, if d.existingSite j then 0 else ∑ t ∈ d.powerSites j, bit (x.link t j))/((p.sites : ℝ)*p.plants)
  sense := .max

end
end WholeReference
