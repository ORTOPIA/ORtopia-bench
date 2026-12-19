import ModelJudge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

/- Challenge 1 per-unit input construction and the selected full SC-AC-OPF
(2.8). Base and contingencies share the same physical flow formulas. -/
structure Parameter where
  buses : Nat
  generators : Nat
  branches : Nat
  contingencies : Nat
  loads : Nat
  fixedShunts : Nat
  samples : Fin generators → Nat
abbrev I (p : Parameter) := Fin p.buses
abbrev G (p : Parameter) := Fin p.generators
abbrev E (p : Parameter) := Fin p.branches
abbrev K (p : Parameter) := Fin p.contingencies
abbrev C (p : Parameter) := Option (K p)
structure Branch (p : Parameter) where
  fromBus : I p
  toBus : I p
  circuit : String
  online : Bool
  transformer : Bool
  resistance : ℝ
  reactance : ℝ
  charge : ℝ
  magG : ℝ
  magB : ℝ
  winding1 : ℝ
  winding2 : ℝ
  degrees : ℝ
  rating : Bool → ℝ
structure Generator (p : Parameter) where
  bus : I p
  id : String
  online : Bool
  loP : ℝ
  hiP : ℝ
  loQ : ℝ
  hiQ : ℝ
  alpha : ℝ
structure Fixed (p : Parameter) where
  bus : I p
  online : Bool
  active : ℝ
  reactive : ℝ
structure Input (p : Parameter) where
  base : ℝ
  reference : I p
  busNumber : I p → Nat
  area : I p → Nat
  voltageBase : I p → ℝ
  loV : Bool → I p → ℝ
  hiV : Bool → I p → ℝ
  branch : E p → Branch p
  gen : G p → Generator p
  outage : K p → E p ⊕ G p
  load : Fin p.loads → Fixed p
  fixedShunt : Fin p.fixedShunts → Fixed p
  switched : I p → Bool
  blockCount : I p → Fin 8 → Nat
  blockSusceptance : I p → Fin 8 → ℝ
  sampleMW : (g : G p) → Fin (p.samples g) → ℝ
  sampleCost : (g : G p) → Fin (p.samples g) → ℝ

structure State (p : Parameter) where
  voltage : I p → ℝ
  angle : I p → ℝ
  shunt : I p → ℝ
  active : G p → ℝ
  reactive : G p → ℝ
  busSlack : I p → Bool → Bool → Fin 3 → ℝ
  branchSlack : E p → Fin 3 → ℝ
structure Run (p : Parameter) where
  state : C p → State p
  delta : K p → ℝ
  weights : (g : G p) → Fin (p.samples g) → ℝ
structure Plan (p : Parameter) where
  active : G p → ℝ
  reactive : G p → ℝ
  shunt : C p → I p → ℝ
abbrev Value (_ : Parameter) := ℝ

private def branchOn {p : Parameter} (d : Input p) (k : C p) (e : E p) : Bool :=
  (d.branch e).online && match k with
    | none => true
    | some c => d.outage c != .inl e
private def genOn {p : Parameter} (d : Input p) (k : C p) (g : G p) : Bool :=
  (d.gen g).online && match k with
    | none => true
    | some c => d.outage c != .inr g
private def responds {p : Parameter} (d : Input p) (k : K p) (g : G p) : Bool :=
  let a := d.area (d.gen g).bus
  match d.outage k with
    | .inr v => a == d.area (d.gen v).bus
    | .inl e => a == d.area (d.branch e).fromBus || a == d.area (d.branch e).toBus
private def fixed {p : Parameter} {n : Nat} (rec : Fin n → Fixed p) (i : I p) (q : Bool) : ℝ :=
  ∑ j, if (rec j).online ∧ (rec j).bus = i then
    (if q then (rec j).reactive else (rec j).active) else 0
private def shuntLimit {p : Parameter} (d : Input p) (i : I p) (upper : Bool) : ℝ :=
  let block := fun b : Fin 8 => (d.blockCount i b : ℝ)*d.blockSusceptance i b/d.base
  if d.switched i then ∑ b, if ∀ j ≤ b, block j ≠ 0 then
      (if upper then max 0 (block b) else min 0 (block b)) else 0
  else 0
private def inSegment {p : Parameter} (d : Input p) (s : Fin 3) (v : ℝ) : Prop :=
  0 ≤ v ∧ (s = 0 → v ≤ 2/d.base) ∧ (s = 1 → v ≤ 50/d.base)
private def unitCost (s : Fin 3) : ℝ := if s = 0 then 1000 else if s = 1 then 5000 else 1000000
-- false denotes the origin endpoint, true the destination. Reversing the
-- endpoint reverses the signed angle including the phase shift.
private def flow {p : Parameter} (d : Input p) (x : State p) (e : E p) (dest : Bool) : ℝ × ℝ :=
  let z := d.branch e
  let i := if dest then z.toBus else z.fromBus
  let j := if dest then z.fromBus else z.toBus
  let g := z.resistance/(z.resistance^2+z.reactance^2)
  let b := -z.reactance/(z.resistance^2+z.reactance^2)
  let tap := if z.transformer then z.winding1/z.winding2 else 1
  let phase := if z.transformer then z.degrees*Real.pi/180 else 0
  let theta := x.angle i-x.angle j+(if dest then phase else -phase)
  let selfG := if z.transformer && !dest then g/tap^2+z.magG else g
  let selfB := if z.transformer then (if dest then b else b/tap^2+z.magB) else b+z.charge/2
  let mag := x.voltage i*x.voltage j
  (selfG*(x.voltage i)^2-(g/tap*Real.cos theta+b/tap*Real.sin theta)*mag,
   -selfB*(x.voltage i)^2+(b/tap*Real.cos theta-g/tap*Real.sin theta)*mag)
private def bounds {p : Parameter} (d : Input p) (k : C p) (x : State p) : Prop :=
  (∀ i, d.loV k.isSome i ≤ x.voltage i ∧ x.voltage i ≤ d.hiV k.isSome i ∧
        shuntLimit d i false ≤ x.shunt i ∧ x.shunt i ≤ shuntLimit d i true ∧
        ∀ q plus s, inSegment d s (x.busSlack i q plus s)) ∧
  (∀ g, let v := d.gen g
        if genOn d k g then v.loP/d.base ≤ x.active g ∧ x.active g ≤ v.hiP/d.base ∧
                              v.loQ/d.base ≤ x.reactive g ∧ x.reactive g ≤ v.hiQ/d.base
        else x.active g = 0 ∧ x.reactive g = 0) ∧
  ∀ e, (d.branch e).online = true → ∀ s, inSegment d s (x.branchSlack e s)
private def ratings {p : Parameter} (d : Input p) (k : C p) (x : State p) : Prop :=
  ∀ e, branchOn d k e = true → ∀ dest : Bool,
    let b := d.branch e
    let y := flow d x e dest
    let i := if dest then b.toBus else b.fromBus
    let cap := b.rating k.isSome/d.base * (if b.transformer then 1 else x.voltage i)
    y.1^2+y.2^2 ≤ (cap+∑ s, x.branchSlack e s)^2
private def balance {p : Parameter} (d : Input p) (k : C p) (x : State p) : Prop :=
  ∀ i, ∀ q : Bool,
    let powers := ∑ g, if genOn d k g ∧ (d.gen g).bus = i then
      (if q then x.reactive g else x.active g) else 0
    let flows := ∑ e, if branchOn d k e then
      let f := fun dest => if q then (flow d x e dest).2 else (flow d x e dest).1
      (if (d.branch e).fromBus = i then f false else 0) +
      (if (d.branch e).toBus = i then f true else 0) else 0
    let shunt := fixed d.fixedShunt i q / d.base
    powers-fixed d.load i q/d.base+
      (if q then shunt+x.shunt i else -shunt)*(x.voltage i)^2 - flows =
      (∑ s, x.busSlack i q true s) - ∑ s, x.busSlack i q false s
private def saturation (val lo hi residual : ℝ) : Prop :=
  (0 ≤ val-lo ∧ residual ≤ 0 ∧ (val-lo)*residual=0) ∨
  (val-hi ≤ 0 ∧ 0 ≤ residual ∧ (val-hi)*residual=0)
private def response {p : Parameter} (d : Input p) (v : Run p) : Prop :=
  ∀ k g, genOn d (some k) g = true →
    let gdata := d.gen g
    let x := v.state (some k)
    let base := v.state none
    (if responds d k g then saturation (x.active g) (gdata.loP/d.base) (gdata.hiP/d.base)
                              (base.active g+gdata.alpha*v.delta k-x.active g)
     else x.active g=base.active g) ∧
    saturation (x.reactive g) (gdata.loQ/d.base) (gdata.hiQ/d.base)
      (base.voltage gdata.bus-x.voltage gdata.bus)
private def interpolation {p : Parameter} (d : Input p) (v : Run p) : Prop :=
  ∀ g, (d.gen g).online = true →
    (∀ h, 0 ≤ v.weights g h) ∧ (∑ h, v.weights g h) = 1 ∧
    (∑ h, d.sampleMW g h/d.base*v.weights g h) = (v.state none).active g
private def penalty {p : Parameter} (d : Input p) (k : C p) (x : State p) : ℝ :=
  ∑ s, unitCost s*d.base*((∑ i, (x.busSlack i true true s+x.busSlack i true false s+
    x.busSlack i false true s+x.busSlack i false false s)) +
    ∑ e, if branchOn d k e then x.branchSlack e s else 0)
private def valid {p : Parameter} (d : Input p) : Prop :=
  0 < p.contingencies ∧ 0 < d.base ∧ Function.Injective d.busNumber ∧
  (∀ i, 1 ≤ d.busNumber i ∧ d.busNumber i ≤ 999997 ∧ 0 < d.area i ∧ 0 < d.voltageBase i ∧
    ∀ b, 0 ≤ d.loV b i ∧ d.loV b i ≤ d.hiV b i) ∧
  (∀ e, let b := d.branch e
        (∀ k, 0 ≤ b.rating k) ∧
        (if b.transformer then -180 < b.degrees ∧ b.degrees ≤ 180 ∧ b.winding1 ≠ 0 ∧
            b.winding2 ≠ 0 ∧ b.resistance^2+b.reactance^2 ≠ 0
         else b.fromBus ≠ b.toBus ∧ b.reactance ≠ 0 ∧ d.voltageBase b.fromBus = d.voltageBase b.toBus)) ∧
  (∀ e f, let b := d.branch e
          let c := d.branch f
          b.circuit=c.circuit → ((b.fromBus=c.fromBus ∧ b.toBus=c.toBus) ∨
              (b.fromBus=c.toBus ∧ b.toBus=c.fromBus)) → e=f) ∧
  (∀ g f, (d.gen g).id=(d.gen f).id → (d.gen g).bus=(d.gen f).bus → g=f) ∧
  (∀ k, match d.outage k with | .inl e => (d.branch e).online = true | .inr g => (d.gen g).online = true) ∧
  (∀ g, let v := d.gen g
        0 ≤ v.alpha ∧ v.loP ≤ v.hiP ∧ v.loQ ≤ v.hiQ ∧ 0 < p.samples g ∧
        (∀ h j, d.sampleMW g h = d.sampleMW g j → d.sampleCost g h = d.sampleCost g j) ∧
        ∀ h j l, d.sampleMW g h < d.sampleMW g j → d.sampleMW g j < d.sampleMW g l →
          (d.sampleCost g j-d.sampleCost g h)*(d.sampleMW g l-d.sampleMW g j) ≤
          (d.sampleCost g l-d.sampleCost g j)*(d.sampleMW g j-d.sampleMW g h))

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Run p
  accepts := valid
  feasible := fun d v => (v.state none).angle d.reference = 0 ∧ response d v ∧ interpolation d v ∧
    ∀ k, bounds d k (v.state k) ∧ ratings d k (v.state k) ∧ balance d k (v.state k)
  observe := fun _ v => ⟨(v.state none).active,(v.state none).reactive,fun k => (v.state k).shunt⟩
  value := fun d v => (∑ g, if (d.gen g).online then ∑ h, d.sampleCost g h*v.weights g h else 0) +
    penalty d none (v.state none)/2 + (∑ k : K p, penalty d (some k) (v.state (some k)))/(2*p.contingencies)
  sense := .min
end
end WholeReference
