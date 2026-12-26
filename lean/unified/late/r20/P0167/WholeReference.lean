import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  thermal : Nat
  vertices : Fin thermal → Nat
  buses : Nat
  lines : Nat
  wind : Nat
  storage : Nat
  loads : Nat
  extraPeriods : Nat

abbrev Period (p : Parameter) := Fin (p.extraPeriods+1)
abbrev Gen (p : Parameter) := Fin p.thermal
abbrev Bus (p : Parameter) := Fin p.buses
abbrev Line (p : Parameter) := Fin p.lines
abbrev Store (p : Parameter) := Fin p.storage
structure Input (p : Parameter) where
  duration : Period p → ℝ
  busGenerators : Bus p → Finset (Gen p)
  busWinds : Bus p → Finset (Fin p.wind)
  busStores : Bus p → Finset (Store p)
  busLoads : Bus p → Finset (Fin p.loads)
  fromBus : Line p → Bus p
  toBus : Line p → Bus p
  referenceBus : Bus p
  costVertex : (g : Gen p) → Fin (p.vertices g) → ℝ
  powerVertex : (g : Gen p) → Fin (p.vertices g) → ℝ
  lostLoadCost : ℝ
  excessCost : ℝ
  upTime : Gen p → Nat
  downTime : Gen p → Nat
  minPower : Gen p → ℝ
  maxPower : Gen p → ℝ
  upRamp : Gen p → ℝ
  downRamp : Gen p → ℝ
  startRamp : Gen p → ℝ
  stopRamp : Gen p → ℝ
  initialCommit : Gen p → Bool
  initialPower : Gen p → ℝ
  historyStartup : Gen p → Nat → ℝ
  historyShutdown : Gen p → Nat → ℝ
  windAvailable : Fin p.wind → Period p → ℝ
  demand : Fin p.loads → Period p → ℝ
  chargeEfficiency : Store p → ℝ
  dischargeEfficiency : Store p → ℝ
  chargeLimit : Store p → ℝ
  dischargeLimit : Store p → ℝ
  minState : Store p → ℝ
  maxState : Store p → ℝ
  initialState : Store p → ℝ
  susceptance : Line p → ℝ
  flowLimit : Line p → ℝ

structure Plan (p : Parameter) where
  commit : Gen p → Period p → Bool
  startup : Gen p → Period p → ℝ
  shutdown : Gen p → Period p → ℝ
  weight : (g : Gen p) → Fin (p.vertices g) → Period p → ℝ
  power : Gen p → Period p → ℝ
  wind : Fin p.wind → Period p → ℝ
  curtail : Fin p.wind → Period p → ℝ
  charge : Store p → Period p → ℝ
  discharge : Store p → Period p → ℝ
  state : Store p → Period p → ℝ
  flow : Line p → Period p → ℝ
  angle : Bus p → Period p → ℝ
  shed : Bus p → Period p → ℝ
  excess : Bus p → Period p → ℝ

abbrev Value (_ : Parameter) := ℝ
def bit (b : Bool) : ℝ := if b then 1 else 0

-- history 0 is the last instant before the modeled horizon, history 1 the one before that.
def lag {p : Parameter} {α : Type} (x : Period p → α) (history : Nat → α) (t : Period p) (k : Nat) : α :=
  if k ≤ t.val then x ⟨t.val-k, lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ else history (k-t.val-1)

def legal {p : Parameter} (d : Input p) : Prop :=
  (∀ t, 0 < d.duration t) ∧ (∀ g, 0 < p.vertices g) ∧
  (∀ u, 0 < d.dischargeEfficiency u)

def thermalOk {p : Parameter} (d : Input p) (x : Plan p) (g : Gen p) (t : Period p) : Prop :=
  let active := bit (x.commit g t)
  let prior := bit (lag (x.commit g) (fun _ => d.initialCommit g) t 1)
  let p0 := lag (x.power g) (fun _ => d.initialPower g) t 1
  0 ≤ x.startup g t ∧ 0 ≤ x.shutdown g t ∧ active - prior = x.startup g t - x.shutdown g t ∧
  (∑ k : Fin (d.upTime g), lag (x.startup g) (d.historyStartup g) t k.val) ≤ active ∧
  (∑ k : Fin (d.downTime g), lag (x.shutdown g) (d.historyShutdown g) t k.val) ≤ 1-active ∧
  (∀ i, 0 ≤ x.weight g i t) ∧ (∑ i, x.weight g i t) = active ∧
  x.power g t = (∑ i, x.weight g i t * d.powerVertex g i) ∧
  active * d.minPower g ≤ x.power g t ∧ x.power g t ≤ active * d.maxPower g ∧
  x.power g t - p0 ≤ prior * d.upRamp g + (1-prior)*d.startRamp g ∧
  p0 - x.power g t ≤ active * d.downRamp g + (1-active)*d.stopRamp g

def feasible {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ g t, thermalOk d x g t) ∧
  (∀ w t, 0 ≤ x.wind w t ∧ 0 ≤ x.curtail w t ∧ x.wind w t + x.curtail w t = d.windAvailable w t) ∧
  (∀ u t, 0 ≤ x.charge u t ∧ x.charge u t ≤ d.chargeLimit u ∧
    0 ≤ x.discharge u t ∧ x.discharge u t ≤ d.dischargeLimit u ∧
    d.minState u ≤ x.state u t ∧ x.state u t ≤ d.maxState u ∧
    x.state u t = lag (x.state u) (fun _ => d.initialState u) t 1 +
      (d.chargeEfficiency u*x.charge u t - x.discharge u t / d.dischargeEfficiency u)*d.duration t) ∧
  (∀ t, x.angle d.referenceBus t = 0) ∧
  (∀ l t, x.flow l t = d.susceptance l * (x.angle (d.toBus l) t - x.angle (d.fromBus l) t) ∧
    -d.flowLimit l ≤ x.flow l t ∧ x.flow l t ≤ d.flowLimit l) ∧
  (∀ b t, let power := ∑ g ∈ d.busGenerators b, x.power g t
          let demand := ∑ i ∈ d.busLoads b, d.demand i t
          0 ≤ x.shed b t ∧ x.shed b t ≤ demand ∧ 0 ≤ x.excess b t ∧ x.excess b t ≤ power ∧
            power + (∑ w ∈ d.busWinds b, x.wind w t) + (∑ u ∈ d.busStores b, x.discharge u t) +
              (∑ l, if d.toBus l = b then x.flow l t else 0) + x.shed b t =
            demand + (∑ l, if d.fromBus l = b then x.flow l t else 0) +
              (∑ u ∈ d.busStores b, x.charge u t) + x.excess b t)

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := legal
  feasible := feasible
  observe := fun _ x => x
  value := fun d x => ∑ t, d.duration t * ((∑ g, ∑ i, d.costVertex g i * x.weight g i t) +
    ∑ b, (d.lostLoadCost * x.shed b t + d.excessCost * x.excess b t))
  sense := .min

end
end WholeReference
