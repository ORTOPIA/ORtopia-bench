import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  services : Nat
  terminals : Nat
  chargers : Nat
  sites : Nat
  extraMinutes : Nat

abbrev Trip (p : Parameter) := Fin p.services
abbrev Station (p : Parameter) := Fin p.terminals
abbrev Charger (p : Parameter) := Fin p.chargers
abbrev Site (p : Parameter) := Fin p.sites
abbrev Time (p : Parameter) := Fin (p.extraMinutes+1)
structure Input (p : Parameter) where
  beginTrip : Trip p → ℝ
  endTrip : Trip p → ℝ
  deadhead : Trip p → Trip p → ℝ
  depotTravel : Trip p → ℝ
  originStation : Trip p → Station p
  site : Station p → Site p
  depotSite : Site p
  leaves : Finset (Site p)
  battery : ℝ
  minSoc : ℝ
  maxSoc : ℝ
  fromDepotEnergy : Trip p → ℝ
  toDepotEnergy : Trip p → ℝ
  driveEnergy : Trip p → ℝ
  deadEnergy : Trip p → Trip p → ℝ
  chargerPower : Charger p → ℝ
  terminalLimit : Station p → ℝ
  depotLimit : ℝ
  busPower : ℝ
  pvMax : Site p → ℝ
  storageMax : Site p → ℝ
  weather : Fin 3 → Site p → Time p → ℝ
  buyMax : Site p → ℝ
  gridLimit : Site p → ℝ
  chargeEfficiency : ℝ
  dischargeEfficiency : ℝ
  reactiveLimit : Site p → ℝ
  background : Site p → Time p → ℝ
  resistance : Site p → ℝ
  reactance : Site p → ℝ
  presentValue : ℝ
  busCost : ℝ
  plugCost : Charger p → ℝ
  pvCost : Site p → ℝ
  storeCost : Site p → ℝ
  tariff : Site p → Time p → ℝ

structure Energy where
  buy : ℝ
  direct : ℝ
  charging : ℝ
  discharging : ℝ
  stored : ℝ
  chargeMode : Bool

structure Plan (p : Parameter) where
  follow : Trip p → Trip p → Bool
  first : Trip p → Bool
  last : Trip p → Bool
  soc : Trip p → ℝ
  depotSoc : Trip p → ℝ
  enabled : Station p → Bool
  plugs : Station p → Charger p → Nat
  depotPlugs : Charger p → Nat
  connected : Trip p → Trip p → Time p → Bool
  power : Trip p → Trip p → Time p → ℝ
  depotConnected : Trip p → Charger p → Time p → Bool
  depotPower : Trip p → Charger p → Time p → ℝ
  energySite : Site p → Bool
  photovoltaic : Site p → ℝ
  storage : Site p → ℝ
  energy : Site p → Fin 3 → Time p → Energy
  reactive : Site p → Time p → ℝ

abbrev Value (_ : Parameter) := ℝ
def bit (b : Bool) : ℝ := if b then 1 else 0
def terminalLoad {p : Parameter} (d : Input p) (x : Plan p) (n : Station p) (t : Time p) : ℝ :=
  ∑ i, if d.originStation i = n then ∑ j, x.power i j t else 0
def siteLoad {p : Parameter} (d : Input p) (x : Plan p) (s : Site p) (t : Time p) : ℝ :=
  (∑ n, if d.site n = s then terminalLoad d x n t else 0) +
    if d.depotSite = s then ∑ i, ∑ k, x.depotPower i k t else 0

def vehicleOk {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  let upper := d.maxSoc*d.battery
  let lower := d.minSoc*d.battery
  (∀ i, bit (x.first i) + (∑ j, bit (x.follow j i)) = 1 ∧ bit (x.last i) + (∑ j, bit (x.follow i j)) = 1 ∧
    lower ≤ x.soc i ∧ x.soc i ≤ upper ∧ lower ≤ x.depotSoc i ∧ x.depotSoc i ≤ upper ∧
    (x.first i = true → x.soc i ≤ upper-d.fromDepotEnergy i-d.driveEnergy i) ∧
    (x.last i = true → x.depotSoc i ≤ x.soc i-d.toDepotEnergy i ∧
      upper ≤ x.depotSoc i + (∑ k, ∑ t, x.depotPower i k t)/60)) ∧
  (∀ i j, let ready := d.endTrip i+d.deadhead i j
          let charged := (∑ t, x.power i j t)/60
          (x.follow i j = true → i ≠ j ∧ ready ≤ d.beginTrip j ∧
            x.soc j ≤ x.soc i+charged-d.deadEnergy i j-d.driveEnergy j) ∧
          (i ≠ j → ready ≤ d.beginTrip j → x.soc i + charged ≤ upper) ∧
          (∀ t : Time p, 0 ≤ x.power i j t ∧ x.power i j t ≤ d.busPower*bit (x.connected i j t) ∧
            (x.connected i j t = true → x.follow i j = true ∧ x.enabled (d.originStation i) = true ∧
              ready ≤ t.val ∧ (t.val : ℝ) < d.beginTrip j))) ∧
  (∀ i t, (∑ k, bit (x.depotConnected i k t)) ≤ bit (x.last i) ∧ ∀ k, 0 ≤ x.depotPower i k t ∧
    x.depotPower i k t ≤ min d.busPower (d.chargerPower k) * bit (x.depotConnected i k t) ∧
    (x.depotConnected i k t = true → d.endTrip i+d.depotTravel i ≤ t.val))

def chargerOk {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ k, x.depotPlugs k ≤ p.services ∧ ∀ t, (∑ i, bit (x.depotConnected i k t)) ≤ x.depotPlugs k) ∧
  (∑ k, (x.depotPlugs k : ℝ)*d.chargerPower k) ≤ d.depotLimit ∧
  (∀ n, (∀ k, x.plugs n k ≤ p.services) ∧ (∑ k, (x.plugs n k : ℝ)) ≤ p.services*bit (x.enabled n) ∧
    (∑ k, (x.plugs n k : ℝ)*d.chargerPower k) ≤ d.terminalLimit n ∧
    ∀ t, (∑ i, if d.originStation i = n then ∑ j, bit (x.connected i j t) else 0) ≤ (∑ k, (x.plugs n k : ℝ)) ∧
      terminalLoad d x n t ≤ ∑ k, (x.plugs n k : ℝ)*d.chargerPower k)

def energyOk {p : Parameter} (d : Input p) (x : Plan p) (s : Site p) (w : Fin 3) (t : Time p) : Prop :=
  let e := x.energy s w t
  let capacity := x.storage s
  let before := if t.val = 0 then capacity/2 else
    (x.energy s w ⟨t.val-1, lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩).stored
  let demand := siteLoad d x s t
  let active := -d.background s t + e.direct + e.discharging - demand
  let reactive := -(33/100 : ℝ)*d.background s t + x.reactive s t
  let voltage := 1 + d.resistance s*active + d.reactance s*reactive
  0 ≤ e.buy ∧ e.buy ≤ d.buyMax s ∧ 0 ≤ e.direct ∧ 0 ≤ e.charging ∧ 0 ≤ e.discharging ∧
  e.direct + e.charging ≤ d.weather w s t*x.photovoltaic s ∧ demand ≤ e.direct+e.discharging+e.buy ∧
  e.stored = before + (d.chargeEfficiency*e.charging-e.discharging/d.dischargeEfficiency)/60 ∧
  capacity/10 ≤ e.stored ∧ e.stored ≤ 9*capacity/10 ∧ e.charging ≤ capacity/2 ∧ e.discharging ≤ capacity/2 ∧
  e.charging ≤ d.storageMax s/2*bit e.chargeMode ∧ e.discharging ≤ d.storageMax s/2*(1-bit e.chargeMode) ∧
  (t = Fin.last p.extraMinutes → capacity/2 ≤ e.stored) ∧
  (s ∈ d.leaves → |active| ≤ d.gridLimit s ∧ |reactive| ≤ d.gridLimit s ∧ 9/10 ≤ voltage ∧ voltage ≤ 105/100)

def feasible {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  vehicleOk d x ∧ chargerOk d x ∧
  (∀ s, 0 ≤ x.photovoltaic s ∧ x.photovoltaic s ≤ d.pvMax s*bit (x.energySite s) ∧
    0 ≤ x.storage s ∧ x.storage s ≤ d.storageMax s*bit (x.energySite s) ∧
    ∀ t, 0 ≤ x.reactive s t ∧ x.reactive s t ≤ d.reactiveLimit s) ∧
  (∀ s w t, energyOk d x s w t)

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => 0 < d.dischargeEfficiency
  feasible := feasible
  observe := fun _ x => x
  value := fun d x => d.presentValue * (d.busCost*(∑ i, bit (x.first i)) +
    (∑ k, d.plugCost k*((x.depotPlugs k : ℝ) + ∑ n, (x.plugs n k : ℝ))) +
    (∑ s, (d.pvCost s*x.photovoltaic s + d.storeCost s*x.storage s))) +
    (∑ s, ∑ w, ∑ t, d.tariff s t*(x.energy s w t).buy)/180
  sense := .min

end
end WholeReference
