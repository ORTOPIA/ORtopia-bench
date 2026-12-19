import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  trips : Nat
  sites : Nat
  types : Nat
  hours : Nat

abbrev Trip (p : Parameter) := Fin p.trips
abbrev Site (p : Parameter) := Fin p.sites
abbrev Bus (p : Parameter) := Fin p.types
abbrev Hour (p : Parameter) := Fin p.hours
structure Input (p : Parameter) where
  depot : Site p → Bool
  eligible : Trip p → Bus p → Bool
  mayStart : Site p → Trip p → Bool
  mayFinish : Trip p → Site p → Bool
  link : Trip p → Trip p → Bool
  beginTrip : Trip p → ℝ
  duration : Trip p → ℝ
  direct : Trip p → Trip p → ℝ
  fromSite : Trip p → Site p → ℝ
  toSite : Trip p → Site p → ℝ
  fromEnergy : Trip p → Site p → Bus p → ℝ
  toEnergy : Trip p → Site p → Bus p → ℝ
  directEnergy : Trip p → Trip p → Bus p → ℝ
  tripEnergy : Trip p → Bus p → ℝ
  upperSoc : ℝ
  lowerSoc : ℝ
  battery : Bus p → ℝ
  chargeRate : Bus p → ℝ
  chargeMax : ℝ
  setup : ℝ
  bigM : ℝ
  boundary : Fin (p.hours+1) → ℝ
  busCost : Bus p → ℝ
  chargeFee : ℝ
  electricity : Hour p → Site p → ℝ
  timeCost : Bus p → Hour p → ℝ
  openingCost : Site p → ℝ
  plugCost : Site p → ℝ
  plugLimit : Site p → Nat

structure Plan (p : Parameter) where
  first : Site p → Trip p → Bus p → Bool
  last : Trip p → Site p → Bus p → Bool
  follow : Trip p → Trip p → Bus p → Bool
  charging : Trip p → Site p → Bool
  starts : Trip p → Hour p → Site p → Bool
  occupied : Trip p → Hour p → Site p → Bool
  quantity : Trip p → Hour p → Site p → ℝ
  connectionTime : Trip p → Trip p → Bus p → ℝ
  soc : Trip p → ℝ
  wait : Trip p → Site p → ℝ
  siteOpen : Site p → Bool
  plugs : Site p → Nat

abbrev Value (_ : Parameter) := ℝ
def bit (b : Bool) : ℝ := if b then 1 else 0
def inbound {p : Parameter} (x : Plan p) (i : Trip p) (k : Bus p) : ℝ :=
  (∑ c, bit (x.first c i k)) + ∑ j, bit (x.follow j i k)
def outbound {p : Parameter} (x : Plan p) (i : Trip p) (k : Bus p) : ℝ :=
  (∑ c, bit (x.last i c k)) + ∑ j, bit (x.follow i j k)
def energy {p : Parameter} (x : Plan p) (i : Trip p) (c : Site p) : ℝ := ∑ n, x.quantity i n c
def ready {p : Parameter} (d : Input p) (i : Trip p) (c : Site p) : ℝ :=
  d.beginTrip i + d.duration i + d.toSite i c + d.setup
def chargingTime {p : Parameter} (d : Input p) (x : Plan p) (i : Trip p) (c : Site p) : ℝ :=
  x.wait i c + ready d i c * bit (x.charging i c)

def network {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ c i k, x.first c i k = true ∨ x.last i c k = true → d.depot c = true ∧ d.eligible i k = true) ∧
  (∀ c i k, (x.first c i k = true → d.mayStart c i = true) ∧ (x.last i c k = true → d.mayFinish i c = true)) ∧
  (∀ i j k, x.follow i j k = true → d.link i j = true ∧ d.eligible i k = true ∧ d.eligible j k = true) ∧
  (∀ i, (∑ k, inbound x i k) = 1 ∧ (∑ k, outbound x i k) = 1) ∧
  (∀ i k, inbound x i k = outbound x i k) ∧
  (∀ k c, (∑ i, bit (x.first c i k)) = ∑ i, bit (x.last i c k))

def connection {p : Parameter} (d : Input p) (x : Plan p) (i j : Trip p) (k : Bus p) : Prop :=
  let time := x.connectionTime i j k
  let picked := bit (x.follow i j k)
  let number := ∑ c, bit (x.charging i c)
  let charged := ∑ c, energy x i c
  0 ≤ time ∧ time ≤ d.bigM * picked ∧
  (d.link i j = true →
    d.beginTrip i - d.beginTrip j + d.duration i + time + charged/d.chargeRate k + d.setup*number ≤ d.bigM*(1-picked) ∧
    d.bigM*(picked-1) ≤ time -
      (∑ c, (x.wait i c + (d.toSite i c + d.fromSite j c)*bit (x.charging i c))) + d.direct i j*(number-1) ∧
    d.bigM*(picked-1) ≤ x.soc i - x.soc j - d.tripEnergy i k -
      (∑ c, (d.toEnergy i c k + d.fromEnergy j c k)*bit (x.charging i c)) -
      d.directEnergy i j k*(1-number) + charged)

def socOk {p : Parameter} (d : Input p) (x : Plan p) (i : Trip p) : Prop :=
  0 ≤ x.soc i ∧ x.soc i ≤ (∑ k, d.upperSoc*d.battery k*inbound x i k) ∧
  ∀ k, let travel := ∑ c, d.toEnergy i c k * bit (x.charging i c)
       d.lowerSoc*d.battery k*outbound x i k ≤ x.soc i-d.tripEnergy i k-travel ∧
       d.bigM*((∑ c, bit (x.last i c k))-1) ≤ x.soc i-d.upperSoc*d.battery k-d.tripEnergy i k +
         (∑ c, energy x i c)-travel ∧
       ∀ c, (d.depot c = true → x.soc i ≤ d.battery k - d.fromEnergy i c k + d.bigM*(1-bit (x.first c i k)) ∧
         bit (x.last i c k) ≤ bit (x.charging i c)) ∧
         x.soc i-d.tripEnergy i k-d.toEnergy i c k + energy x i c ≤
           d.battery k + d.bigM*(2-inbound x i k-bit (x.charging i c)) ∧
         chargingTime d x i c + energy x i c / d.chargeRate k ≤ 1440 + d.bigM*(1-inbound x i k)

def stationOk {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ i, (∑ n, ∑ c, bit (x.starts i n c)) ≤ 1) ∧
  (∀ i n, (∑ c, x.quantity i n c) ≤ d.chargeMax * ∑ c, bit (x.starts i n c)) ∧
  (∀ i c, 0 ≤ x.wait i c ∧ x.wait i c ≤ 1440 ∧ energy x i c ≤ d.chargeMax * bit (x.charging i c) ∧
    (∑ n, bit (x.starts i n c)) = bit (x.charging i c) ∧
    (∑ n : Hour p, bit (x.starts i n c)*d.boundary n.castSucc) ≤ chargingTime d x i c ∧
    chargingTime d x i c ≤ (∑ n : Hour p, bit (x.starts i n c)*d.boundary n.succ) ∧
    ∀ n : Hour p, 0 ≤ x.quantity i n c ∧ (d.boundary n.succ < ready d i c → x.starts i n c = false) ∧
      bit (x.occupied i n c) ≤ (∑ m, if m ≤ n then bit (x.starts i m c) else 0) ∧
      ∀ k (m : Hour p), n ≤ m → chargingTime d x i c + x.quantity i n c / d.chargeRate k ≤
        d.boundary m.castSucc + d.bigM*(bit (x.occupied i m c)-bit (x.starts i n c)+2-inbound x i k)) ∧
  (∀ c, (x.plugs c : ℝ) ≤ d.plugLimit c*bit (x.siteOpen c) ∧
    (∑ i, bit (x.charging i c)) ≤ d.bigM * bit (x.siteOpen c) ∧
    (∑ i, bit (x.charging i c)) ≤ p.trips * bit (x.siteOpen c) ∧ ∀ n, (∑ i, bit (x.occupied i n c)) ≤ x.plugs c)

def objective {p : Parameter} (d : Input p) (x : Plan p) : ℝ :=
  (∑ i, ∑ k, ∑ c, d.busCost k*bit (x.first c i k)) +
  (∑ i, ∑ c, (d.chargeFee*bit (x.charging i c) + ∑ n, d.electricity n c*x.quantity i n c)) +
  (∑ i, ∑ k, ∑ n, d.timeCost k n * ((∑ j, x.connectionTime i j k) + d.duration i*outbound x i k +
    (∑ c, d.fromSite i c*bit (x.first c i k)) + ∑ c, d.toSite i c*bit (x.last i c k))) +
  ∑ c, (d.openingCost c*bit (x.siteOpen c) + d.plugCost c*x.plugs c)

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => (∀ k, 0 < d.chargeRate k) ∧ ∀ i, d.link i i = false
  feasible := fun d x => network d x ∧ (∀ i j k, connection d x i j k) ∧ (∀ i, socOk d x i) ∧ stationOk d x
  observe := fun _ x => x
  value := objective
  sense := .min

end
end WholeReference
