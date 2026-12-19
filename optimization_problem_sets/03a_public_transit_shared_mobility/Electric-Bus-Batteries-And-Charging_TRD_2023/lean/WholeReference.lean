import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

structure Parameter where
  routes : Nat
  buses : Nat
  legs : Fin buses → Nat
  terminals : Nat
  batteries : Nat
  chargers : Nat
  cells : Nat
abbrev R (p : Parameter) := Fin p.routes
abbrev B (p : Parameter) := Fin p.buses
abbrev H (p : Parameter) (b : B p) := Fin (p.legs b)
abbrev T (p : Parameter) := Fin p.terminals
abbrev E (p : Parameter) := Fin p.batteries
abbrev C (p : Parameter) := Fin p.chargers
abbrev W (p : Parameter) := Fin p.cells
structure Input (p : Parameter) where
  route : B p → R p
  serves : R p → T p → Bool
  terminal : (b : B p) → H p b → T p
  overlap : (b : B p) → H p b → W p → ℝ
  meanUse : (b : B p) → H p b → ℝ
  deviation : (b : B p) → H p b → ℝ
  uncertainty : R p → ℝ
  batterySize : E p → ℝ
  powerRating : C p → ℝ
  duration : ℝ
  lowerSOC : ℝ
  upperSOC : ℝ
  peak : W p → Bool
  tariff : W p → ℝ
  demandRate : Bool → ℝ
  discount : ℝ
  batteryLife : E p → Nat
  batteryPrice : E p → ℝ
  stationLife : Nat
  stationPrice : ℝ
  stationMaintenance : ℝ
  chargerLife : C p → Nat
  chargerPrice : C p → ℝ
  chargerMaintenance : C p → ℝ
structure Plan (p : Parameter) where
  battery : R p → E p → Bool
  install : T p → C p → Bool
  count : T p → C p → Nat
  event : (b : B p) → H p b → Bool
  used : (b : B p) → H p b → W p → Bool
  power : (b : B p) → H p b → W p → ℝ
  arrival : (b : B p) → H p b → ℝ
  departure : (b : B p) → H p b → ℝ
  peakDemand : T p → Bool → ℝ
abbrev Value (_ : Parameter) := ℝ
private def bit (b : Bool) : ℝ := if b then 1 else 0
private def annual (discount : ℝ) (life : Nat) := discount / (1-1/(1+discount)^life)
private def fleet {p : Parameter} (d : Input p) (r : R p) : ℝ := ∑ b : B p, if d.route b = r then (1:ℝ) else 0
private def capacity {p : Parameter} (d : Input p) (x : Plan p) (r : R p) := ∑ e, d.batterySize e * bit (x.battery r e)
private def forTerminal {p : Parameter} (d : Input p) (t : T p) (f : (b : B p) → H p b → ℝ) :=
  ∑ b : B p, ∑ h : H p b, if d.terminal b h = t then f b h else 0

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => 0 < p.chargers ∧ 0 < d.duration ∧ 0 < d.discount ∧
    0 ≤ d.lowerSOC ∧ d.lowerSOC ≤ d.upperSOC ∧ d.upperSOC ≤ 1 ∧ 0 < d.stationLife ∧
    (∀ e, 0 < d.batteryLife e ∧ 0 ≤ d.batterySize e) ∧ (∀ c, 0 < d.chargerLife c ∧ 0 ≤ d.powerRating c) ∧
    (∀ r, 0 ≤ d.uncertainty r) ∧ (∀ b, 0 < p.legs b ∧ ∀ h, 0 ≤ d.meanUse b h ∧ 0 ≤ d.deviation b h ∧
      d.serves (d.route b) (d.terminal b h) = true ∧ ∀ w, 0 ≤ d.overlap b h w ∧ d.overlap b h w ≤ d.duration)
  feasible := fun d x =>
    let maxPower := (List.ofFn d.powerRating).foldl max 0
    (∀ r, (∑ e, bit (x.battery r e)) = 1) ∧
    (∀ t, (∑ c, bit (x.install t c)) ≤ 1 ∧ (∀ q, 0 ≤ x.peakDemand t q) ∧
      ∀ c, (x.count t c : ℝ) ≤ (∑ r : R p, if d.serves r t then fleet d r else 0)*bit (x.install t c)) ∧
    (∀ b h, let cap := capacity d x (d.route b)
            let loss := d.meanUse b h + min 1 (d.uncertainty (d.route b))*d.deviation b h
            let t := d.terminal b h
            let installed := ∑ c, bit (x.install t c)
            (h.val = 0 → x.arrival b h = d.upperSOC*cap-loss) ∧
            (∀ prev : H p b, prev.val+1 = h.val → x.arrival b h = x.departure b prev-loss) ∧
            0 ≤ x.arrival b h ∧ 0 ≤ x.departure b h ∧
            d.lowerSOC*cap ≤ x.arrival b h ∧ x.arrival b h ≤ d.upperSOC*cap ∧
            d.lowerSOC*cap ≤ x.departure b h ∧ x.departure b h ≤ d.upperSOC*cap ∧
            x.departure b h = x.arrival b h + ∑ w, d.overlap b h w*x.power b h w ∧
            bit (x.event b h) ≤ (∑ w, bit (x.used b h w)) ∧ bit (x.event b h) ≤ installed ∧
            ∀ w, (d.overlap b h w = 0 → x.used b h w = false) ∧
              0 ≤ x.power b h w ∧ x.power b h w ≤ maxPower*bit (x.used b h w) ∧
              x.power b h w ≤ (∑ c, d.powerRating c*bit (x.install t c)) ∧
              bit (x.used b h w) ≤ installed ∧ bit (x.used b h w) ≤ bit (x.event b h)) ∧
    (∀ t w, forTerminal d t (fun b h => bit (x.used b h w)) ≤ (∑ c, (x.count t c : ℝ)) ∧
      forTerminal d t (fun b h => x.power b h w) ≤ (∑ c, d.powerRating c * (x.count t c : ℝ)) ∧
      forTerminal d t (fun b h => d.overlap b h w * x.power b h w) / d.duration ≤ x.peakDemand t (d.peak w))
  observe := fun _ x => x
  value := fun d x =>
    (∑ r, ∑ e, annual d.discount (d.batteryLife e)*d.batteryPrice e*fleet d r*bit (x.battery r e)) +
    (∑ t, ∑ c, (annual d.discount d.stationLife*d.stationPrice+d.stationMaintenance)*bit (x.install t c)) +
    (∑ t, ∑ c, (annual d.discount (d.chargerLife c)*d.chargerPrice c+d.chargerMaintenance c)*(x.count t c : ℝ)) +
    365*(∑ b : B p, ∑ h : H p b, ∑ w, d.tariff w*d.overlap b h w*x.power b h w) +
    12*(∑ t, ∑ q : Bool, d.demandRate q*x.peakDemand t q)
  sense := .min
end
end WholeReference
