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
  lines : Nat
  generators : Nat
abbrev I (p : Parameter) := Fin p.buses
abbrev E (p : Parameter) := Fin p.lines
abbrev G (p : Parameter) := Fin p.generators
structure Input (p : Parameter) where
  fromBus : E p → I p
  toBus : E p → I p
  generatorBus : G p → I p
  demand : I p → ℂ
  shunt : I p → ℂ
  reference : I p → Bool
  leafLine : I p → Option (E p)
  lowG : G p → ℂ
  highG : G p → ℂ
  voltage : I p → Bool → ℝ
  angle : E p → Bool → ℝ
  bigM : ℝ
  admittance : E p → ℂ
  charging : E p → Bool → ℂ
  tap : E p → ℂ
  rating : E p → ℝ
  fixed : G p → ℝ
  linear : G p → ℝ
  quadratic : G p → ℝ
structure Plan (p : Parameter) where
  generation : G p → ℂ
  voltage : I p → ℝ
  angle : I p → ℝ
  square : I p → ℝ
  useLine : E p → Bool
  angleDiff : E p → ℝ
  flow : E p → Bool → ℂ
  gatedSquare : E p → Bool → ℝ
  product : E p → ℂ
  trig : E p → Bool → ℝ
  -- Indices select the sine side and the upper/lower coordinate at each of the eight corners.
  weight : E p → Bool → Bool → Bool → Bool → ℝ
  current : E p → ℝ
abbrev Value (_ : Parameter) := ℝ
private def bit (b : Bool) : ℝ := if b then 1 else 0
private def cc (s : ℂ) : ℂ := ⟨s.re,-s.im⟩
private def mag (s : ℂ) : ℝ := s.re^2+s.im^2
private def between (lo x hi : ℝ) := lo ≤ x ∧ x ≤ hi
private def trigBound (a b : ℝ) (sine high : Bool) : ℝ :=
  if sine then Real.sin (if high then b else a)
  else if high then (if a ≤ 0 ∧ 0 ≤ b then 1 else max (Real.cos a) (Real.cos b))
  else min (Real.cos a) (Real.cos b)
private def trigEnvelopes {p : Parameter} (d : Input p) (x : Plan p) (e : E p) : Prop :=
  let a := d.angle e false; let b := d.angle e true
  let u := max |a| |b|; let half := u/2
  let cs := (Real.cos b-Real.cos a)/(b-a)
  let ss := (Real.sin b-Real.sin a)/(b-a)
  let curve := (1-Real.cos u)/u^2
  let z := bit (x.useLine e); let theta := x.angleDiff e
  let s := x.trig e true; let c := x.trig e false
  let tangent := Real.cos half
  let mid := (Real.sin half-tangent*half)*z+tangent*d.bigM*(1-z);
  -c+cs*theta ≤ (cs*a-Real.cos a)*z + abs cs * d.bigM*(1-z) ∧
  c ≤ z-curve*theta^2+curve*d.bigM^2*(1-z) ∧
  (0 ≤ b → s-tangent*theta ≤ mid) ∧ (a ≤ 0 → -s+tangent*theta ≤ mid) ∧
  (b ≤ 0 → s-ss*theta ≤ (-ss*a+Real.sin a)*z+ss*d.bigM*(1-z)) ∧
  (0 ≤ a → -s+ss*theta ≤ (ss*a-Real.sin a)*z+ss*d.bigM*(1-z)) ∧
  ∀ sine, between (trigBound a b sine false*z) (x.trig e sine) (trigBound a b sine true*z)
private def corners {p : Parameter} (d : Input p) (x : Plan p) (e : E p) : Prop :=
  let i := d.fromBus e; let j := d.toBus e; let z := bit (x.useLine e)
  let v := d.voltage i; let w := d.voltage j
  let t := trigBound (d.angle e false) (d.angle e true)
  (∀ s, let weight := x.weight e s
        (∀ a b c, 0 ≤ weight a b c) ∧
        (∑ a, ∑ b, ∑ c, weight a b c) = z ∧
        (if s then (x.product e).im else (x.product e).re) =
           (∑ a, ∑ b, ∑ c, weight a b c * (v a*w b*t s c)) ∧
        x.trig e s = (∑ a, ∑ b, ∑ c, weight a b c*t s c) ∧
        (let vSum := ∑ a, ∑ b, ∑ c, weight a b c*v a
         between (vSum+(1-z)*v false) (x.voltage i) (vSum+(1-z)*v true)) ∧
        (let wSum := ∑ a, ∑ b, ∑ c, weight a b c*w b
         between (wSum+(1-z)*w false) (x.voltage j) (wSum+(1-z)*w true))) ∧
  (∑ a, ∑ b, ((∑ c, (x.weight e false a b c-x.weight e true a b c)) * (v a*w b))) = 0
private def voltageCuts {p : Parameter} (d : Input p) (x : Plan p) (e : E p) : Prop :=
  let i := d.fromBus e; let j := d.toBus e
  let v := d.voltage i; let w := d.voltage j
  let vs := v false+v true; let ws := w false+w true
  let a := d.angle e false; let b := d.angle e true
  let phi := (b+a)/2; let cd := Real.cos ((b-a)/2)
  let product := x.product e
  let A := vs*ws*(Real.cos phi*product.re + Real.sin phi*product.im)
  let z := bit (x.useLine e)
  between (Real.tan a * product.re) product.im (Real.tan b * product.re) ∧
  ∀ high : Bool, v high*w high*cd*(v (!high)*w (!high)-v high*w high)*z ≤
    A-w high*cd*vs*x.gatedSquare e false-v high*cd*ws*x.gatedSquare e true
private def line {p : Parameter} (d : Input p) (x : Plan p) (e : E p) : Prop :=
  let i := d.fromBus e; let j := d.toBus e; let z := bit (x.useLine e)
  let a := d.angle e false; let b := d.angle e true
  let Y := d.admittance e; let T := d.tap e; let t2 := mag T
  let yc := d.charging e false
  let wi := x.gatedSquare e false; let wj := x.gatedSquare e true
  let W := x.product e; let S := x.flow e false
  x.angleDiff e = x.angle i-x.angle j ∧
  between (a*z-d.bigM*(1-z)) (x.angleDiff e) (b*z+d.bigM*(1-z)) ∧
  (∀ side, let n := if side then j else i
           let lo := d.voltage n false; let hi := d.voltage n true
           mag (x.flow e side) ≤ (d.rating e)^2*z^2 ∧
           between (x.square n-(1-z)*hi^2) (x.gatedSquare e side) (x.square n-(1-z)*lo^2) ∧
           between (lo^2*z) (x.gatedSquare e side) (hi^2*z)) ∧
  S = cc (Y+yc)*(wi : ℂ)/(t2 : ℂ) - cc Y*W/T ∧
  x.flow e true = cc (Y+d.charging e true)*(wj : ℂ)-cc Y*cc W/cc T ∧
  trigEnvelopes d x e ∧ corners d x e ∧ voltageCuts d x e ∧
  mag S ≤ (x.square i/t2)*x.current e ∧
  x.current e = mag Y*(wi/t2+wj-2*(T.re*W.re+T.im*W.im)/t2) -
    mag yc/t2*wi + 2*(yc.re*S.re-yc.im*S.im) ∧
  between 0 (x.current e) (t2*(d.rating e)^2/(d.voltage i false)^2*z)

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => 0 ≤ d.bigM ∧ (∀ i, 0 < d.voltage i false ∧ d.voltage i false ≤ d.voltage i true ∧
    ∀ e, d.leafLine i = some e ↔ d.demand i = 0 ∧ (d.fromBus e = i ∨ d.toBus e = i) ∧
      ∀ f, (d.fromBus f = i ∨ d.toBus f = i) → f = e) ∧
    (∀ e, d.tap e ≠ 0 ∧ d.fromBus e ≠ d.toBus e ∧ d.angle e false < d.angle e true ∧
      ∀ u : ℝ, min 0 (d.angle e false) ≤ u → u ≤ max 0 (d.angle e true) → 0 < Real.cos u)
  feasible := fun d x => (∀ e, line d x e) ∧
    (∀ g, between (d.lowG g).re (x.generation g).re (d.highG g).re ∧
      between (d.lowG g).im (x.generation g).im (d.highG g).im) ∧
    (∀ i, let lo := d.voltage i false; let hi := d.voltage i true
          (d.reference i = true → x.angle i = 0) ∧ between lo (x.voltage i) hi ∧
          between ((x.voltage i)^2) (x.square i) ((lo+hi)*x.voltage i-lo*hi) ∧
          (∑ g : G p, if d.generatorBus g = i then x.generation g else 0) -
            d.demand i - cc (d.shunt i)*(x.square i : ℂ) =
            (∑ e : E p, if d.fromBus e = i then x.flow e false else 0) +
            (∑ e : E p, if d.toBus e = i then x.flow e true else 0))
  observe := fun _ x => x
  value := fun d x => ∑ g : G p, (d.quadratic g*(x.generation g).re^2+d.linear g*(x.generation g).re +
    d.fixed g*(match d.leafLine (d.generatorBus g) with | some e => bit (x.useLine e) | none => 1))
  sense := .min
end
end WholeReference
