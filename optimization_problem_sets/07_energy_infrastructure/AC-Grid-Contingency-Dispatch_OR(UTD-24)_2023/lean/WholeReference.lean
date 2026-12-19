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
  generators : Nat
  lines : Nat
  outages : Nat
abbrev N (p : Parameter) := Fin p.buses
abbrev G (p : Parameter) := Fin p.generators
abbrev E (p : Parameter) := Fin p.lines
abbrev K (p : Parameter) := Fin p.outages
abbrev S (p : Parameter) := Option (K p)
structure Input (p : Parameter) where
  refBus : N p
  endpoint : E p → Bool → N p
  genBus : G p → N p
  onlineLine : E p → K p → Bool
  onlineGen : G p → K p → Bool
  voltageBound : N p → Bool → Bool → ℝ
  genBound : G p → Bool → Bool → ℝ
  shuntBound : N p → Bool → ℝ
  load : N p → Bool → ℝ
  droop : G p → ℝ
  rating : E p → Bool → ℝ
  conductance : E p → ℝ
  susceptance : E p → ℝ
  charge : E p → ℝ
  generationCost : G p → ℝ → ℝ
  linePenalty : E p → ℝ → ℝ
  busPenalty : N p → Bool → ℝ → ℝ
structure Plan (p : Parameter) where
  voltage : N p → S p → ℝ
  angle : N p → S p → ℝ
  generation : G p → S p → Bool → ℝ
  flow : E p → Bool → S p → Bool → ℝ
  shunt : N p → S p → ℝ
  frequencyDrop : K p → ℝ
  voltageDeviation : N p → K p → Bool → ℝ
  genDeviation : G p → K p → Bool → ℝ
  overload : E p → Bool → S p → ℝ
  residual : N p → S p → Bool → ℝ
abbrev Value (_ : Parameter) := ℝ
private def between (lo v hi : ℝ) := lo ≤ v ∧ v ≤ hi
private def comp (x y : ℝ) := 0 ≤ x ∧ 0 ≤ y ∧ x*y = 0
private def isOnline {p : Parameter} (f : K p → Bool) : S p → Bool
  | none => true
  | some k => f k
private def convexOn (domain : ℝ → Prop) (f : ℝ → ℝ) :=
  ∀ a b w : ℝ, domain a → domain b → 0 ≤ w → w ≤ 1 → f (w*a+(1-w)*b) ≤ w*f a+(1-w)*f b
private def controls {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ g s q, if isOnline (d.onlineGen g) s then
    between (d.genBound g q false) (x.generation g s q) (d.genBound g q true)
    else x.generation g s q = 0) ∧
  (∀ g k, if d.onlineGen g k then
    let n := d.genBus g; let q := x.generation g (some k) true; let v := x.voltage n (some k)
    let a := x.generation g (some k) false
    let up := x.voltageDeviation n k true; let down := x.voltageDeviation n k false
    let more := x.genDeviation g k true; let less := x.genDeviation g k false
    up-down = v-x.voltage n none ∧ comp down (d.genBound g true true-q) ∧ comp up (q-d.genBound g true false) ∧
    more-less = a-(x.generation g none false+d.droop g*x.frequencyDrop k) ∧
    comp less (d.genBound g false true-a) ∧ comp more (a-d.genBound g false false)
   else ∀ q, x.genDeviation g k q = 0) ∧
  (∀ n k, (¬∃ g, d.genBus g = n ∧ d.onlineGen g k = true) → ∀ q, x.voltageDeviation n k q = 0)
private def network {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ e side s, if isOnline (d.onlineLine e) s then
    let i := d.endpoint e side; let j := d.endpoint e (!side)
    let v := x.voltage i s; let angle := x.angle i s-x.angle j s; let u := v*x.voltage j s
    let g := d.conductance e; let b := d.susceptance e
    let a := x.flow e side s false; let q := x.flow e side s true; let slack := x.overload e side s
    a = g*v^2-u*(g*Real.cos angle+b*Real.sin angle) ∧
    q = -(b+d.charge e/2)*v^2+u*(b*Real.cos angle-g*Real.sin angle) ∧
    0 ≤ slack ∧
    (let bound := d.rating e s.isSome*v+slack
     0 ≤ bound ∧ a^2+q^2 ≤ bound^2)
   else x.flow e side s false = 0 ∧ x.flow e side s true = 0 ∧ x.overload e side s = 0) ∧
  (∀ s, x.angle d.refBus s = 0 ∧ ∀ n,
    between (d.voltageBound n s.isSome false) (x.voltage n s) (d.voltageBound n s.isSome true) ∧
    between (d.shuntBound n false) (x.shunt n s) (d.shuntBound n true) ∧ ∀ q : Bool,
      let injected := ∑ g : G p, if d.genBus g = n then x.generation g s q else 0
      let through := ∑ e : E p, ∑ side : Bool, if d.endpoint e side = n then x.flow e side s q else 0
      injected-d.load n q+(if q then x.shunt n s*(x.voltage n s)^2 else 0)-through = x.residual n s q)
private def penalty {p : Parameter} (d : Input p) (x : Plan p) (s : S p) :=
  (∑ e : E p, if isOnline (d.onlineLine e) s then (∑ side : Bool, d.linePenalty e (x.overload e side s)) else 0) +
    ∑ n, ∑ q : Bool, d.busPenalty n q (x.residual n s q)

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => 0 < p.outages ∧
    (∀ n, d.voltageBound n true false ≤ d.voltageBound n false false ∧
      d.voltageBound n false false ≤ d.voltageBound n false true ∧ d.voltageBound n false true ≤ d.voltageBound n true true) ∧
    (∀ g, 0 ≤ d.droop g) ∧
    (∀ e, 0 < d.rating e false ∧ d.rating e false ≤ d.rating e true ∧
      convexOn (fun v => 0 ≤ v) (d.linePenalty e) ∧ ∀ a b, 0 ≤ a → a ≤ b → d.linePenalty e a ≤ d.linePenalty e b) ∧
    (∀ n q, let f := d.busPenalty n q
            convexOn (fun _ => True) f ∧ (∀ a, f (-a) = f a) ∧ ¬∃ a b : ℝ, ∀ t, f t = a*t+b)
  feasible := fun d x => controls d x ∧ network d x
  observe := fun _ x => x
  value := fun d x => (∑ g, d.generationCost g (x.generation g none false)) +
    penalty d x none + (∑ k : K p, penalty d x (some k))/(p.outages : ℝ)
  sense := .min
end
end WholeReference
