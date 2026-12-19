import ModelJudge
import Mathlib.Data.Complex.Exponential
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

structure Parameter where
  buses : Nat
  devices : Nat
  generators : Nat
  contingencies : Nat
abbrev I (p : Parameter) := Fin p.buses
abbrev E (p : Parameter) := Fin p.devices
abbrev G (p : Parameter) := Fin p.generators
abbrev K (p : Parameter) := Fin p.contingencies
abbrev State (p : Parameter) := Option (K p)
structure Tariff where
  first : ℝ × ℝ
  more : List (ℝ × ℝ)
private def cost (d : Tariff) (x : ℝ) : ℝ :=
  d.more.foldl (fun c part => max c (part.1*x+part.2)) (d.first.1*x+d.first.2)
structure Input (p : Parameter) where
  reference : State p → I p
  fromBus : E p → I p
  toBus : E p → I p
  transformer : E p → Bool
  deviceOnline : E p → State p → Bool
  generatorOnline : G p → State p → Bool
  generatorBus : G p → I p
  conductance : E p → ℝ
  susceptance : E p → ℝ
  shunt : E p → ℝ
  tap : E p → ℝ
  shift : E p → ℝ
  rating : E p → State p → ℝ
  load : I p → State p → Bool → ℝ
  minV : I p → State p → ℝ
  maxV : I p → State p → ℝ
  responseMinV : I p → ℝ
  responseMaxV : I p → ℝ
  minP : G p → ℝ
  maxP : G p → ℝ
  minQ : G p → ℝ
  maxQ : G p → ℝ
  factor : G p → ℝ
  response : K p → ℝ
  voltageM : G p → ℝ
  reactiveM : G p → ℝ
  genTariff : G p → Tariff
  busTariff : I p → State p → Bool → Tariff
  deviceTariff : E p → State p → Tariff
structure Plan (p : Parameter) where
  setP : G p → ℝ
  setQ : G p → ℝ
  active : G p → State p → ℝ
  reactive : G p → State p → ℝ
  voltage : I p → State p → ℝ
  angle : I p → State p → ℝ
  -- The last two indices are destination end and reactive power, respectively.
  flow : E p → State p → Bool → Bool → ℝ
  overload : E p → State p → ℝ
  imbalance : I p → State p → Bool → Bool → ℝ
  mode : G p → K p → Fin 3 → Bool
  generationCost : G p → ℝ
  deviationCost : I p → State p → Bool → ℝ
  overloadCost : E p → State p → ℝ
  penalty : State p → ℝ
abbrev Value (_ : Parameter) := ℝ
private def bit (b : Bool) : ℝ := if b then 1 else 0
private def between (l v u : ℝ) := l ≤ v ∧ v ≤ u
private def electrical {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  ∀ e k, if d.deviceOnline e k then
    let i := d.fromBus e; let j := d.toBus e
    let isTransformer := d.transformer e
    let ratio := if isTransformer then d.tap e else 1
    let phase := if isTransformer then d.shift e else 0
    let v := x.voltage i k; let w := x.voltage j k
    let cosAngle := Real.cos (x.angle i k-x.angle j k-phase)
    let sinAngle := Real.sin (x.angle i k-x.angle j k-phase)
    let g := d.conductance e; let b := d.susceptance e
    let sh := b+d.shunt e/2
    let prod := v*w/ratio
    x.flow e k false false = g*v^2/ratio^2-prod*(g*cosAngle+b*sinAngle) ∧
    x.flow e k true false = g*w^2-prod*(g*cosAngle-b*sinAngle) ∧
    x.flow e k false true = -sh*v^2/ratio^2-prod*(g*sinAngle-b*cosAngle) ∧
    x.flow e k true true = -sh*w^2+prod*(b*cosAngle+g*sinAngle) ∧
    0 ≤ x.overload e k ∧ x.overloadCost e k = cost (d.deviceTariff e k) (x.overload e k) ∧
    ∀ side : Bool, let bound := if isTransformer then d.rating e k else d.rating e k*(if side then w else v)
                   (x.flow e k side false)^2+(x.flow e k side true)^2 ≤ (bound+x.overload e k)^2
  else (∀ side q, x.flow e k side q = 0) ∧ x.overload e k = 0 ∧ x.overloadCost e k = 0
private def nodal {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  ∀ k, x.angle (d.reference k) k = 0 ∧
    x.penalty k = (∑ i, ∑ q : Bool, x.deviationCost i k q) + ∑ e, x.overloadCost e k ∧
    ∀ i, between (d.minV i k) (x.voltage i k) (d.maxV i k) ∧ ∀ q : Bool,
      let gen := ∑ g : G p, if d.generatorBus g = i ∧ d.generatorOnline g k = true then
             (if q then x.reactive g k else x.active g k) else 0
      let outPower := ∑ e : E p, if d.fromBus e = i then x.flow e k false q else 0
      let inPower := ∑ e : E p, if d.toBus e = i then x.flow e k true q else 0
      let up := x.imbalance i k q true; let down := x.imbalance i k q false
      0 ≤ up ∧ 0 ≤ down ∧ gen-d.load i k q = outPower+inPower+up-down ∧
      x.deviationCost i k q = cost (d.busTariff i k q) (up+down)
private def responseModes {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  ∀ g, x.active g none = x.setP g ∧ x.reactive g none = x.setQ g ∧
    between (d.minP g) (x.setP g) (d.maxP g) ∧ between (d.minQ g) (x.setQ g) (d.maxQ g) ∧
    x.generationCost g = cost (d.genTariff g) (x.setP g) ∧
    ∀ k, if d.generatorOnline g (some k) then
      let i := d.generatorBus g
      let v := x.voltage i (some k); let base := x.voltage i none
      let q := x.reactive g (some k)
      let keep := bit (x.mode g k 0); let high := bit (x.mode g k 1); let low := bit (x.mode g k 2)
      x.active g (some k) = min (d.maxP g) (max (d.minP g) (x.setP g+d.factor g*d.response k)) ∧
      between (d.minQ g) q (d.maxQ g) ∧ keep+high+low = 1 ∧
      ((v = base) ∨ (q = d.maxQ g ∧ between (d.responseMinV i) v base) ∨
        (q = d.minQ g ∧ between base v (d.responseMaxV i))) ∧
      between (-d.voltageM g*(1-keep)) (v-base) (d.voltageM g*(1-keep)) ∧
      between (d.maxQ g-d.reactiveM g*(1-high)) q (d.maxQ g+d.reactiveM g*(1-high)) ∧
      v ≤ base+d.voltageM g*(1-high) ∧
      between (d.minQ g-d.reactiveM g*(1-low)) q (d.minQ g+d.reactiveM g*(1-low)) ∧
      base-d.voltageM g*(1-low) ≤ v
    else x.active g (some k) = 0 ∧ x.reactive g (some k) = 0 ∧ ∀ m, x.mode g k m = false

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => 0 < p.contingencies ∧ (∀ e, d.transformer e = true → 0 < d.tap e) ∧
    (∀ g, d.minP g ≤ d.maxP g ∧ d.minQ g ≤ d.maxQ g ∧ 0 ≤ d.reactiveM g ∧ 0 ≤ d.voltageM g) ∧
    (∀ i k, 0 ≤ d.minV i k ∧ d.minV i k ≤ d.maxV i k)
  feasible := fun d x => electrical d x ∧ nodal d x ∧ responseModes d x
  observe := fun _ x => x
  value := fun _ x => (∑ g, x.generationCost g) + x.penalty none + (∑ k : K p, x.penalty (some k))/(p.contingencies : ℝ)
  sense := .min
end
end WholeReference
