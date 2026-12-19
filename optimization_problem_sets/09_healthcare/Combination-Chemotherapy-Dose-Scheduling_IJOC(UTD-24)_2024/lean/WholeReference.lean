import ModelJudge
import Mathlib.Data.Complex.Exponential
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

structure Parameter where
  steps : Nat
  days : Nat
  cells : Nat
  extraDrugs : Nat
  scenarioTail : Nat
abbrev D (p : Parameter) := Sum (Fin 3) (Fin p.extraDrugs)
abbrev Q (p : Parameter) := Fin p.cells
abbrev K (p : Parameter) := Fin (p.scenarioTail+1)
abbrev T (p : Parameter) := Fin (p.steps+1)
abbrev M (p : Parameter) := Fin p.days
abbrev Level (p : Parameter) := Fin ((p.scenarioTail+1)+1)
private def logPos (x : ℝ) : ℝ := Function.invFun Real.exp x
structure Input (p : Parameter) where
  day : T p → M p
  meal : T p → Bool
  step : ℝ
  volume : ℝ
  elimination : D p → ℝ
  growth : ℝ
  kill : D p → Q p → ℝ
  decay : D p → Q p → ℝ
  initial : Q p → K p → ℝ
  asymptotic : Q p → K p → ℝ
  surgeryAsymptotic : Q p → ℝ
  surgerySize : ℝ
  probability : K p → ℝ
  heterogeneity : K p → Q p → ℝ
  failure : ℝ
  effectiveThreshold : D p → ℝ
  concentrationLimit : D p → ℝ
  initialWhite : ℝ
  fraction : Bool → ℝ
  threshold : Bool → ℝ
  delay : Nat
  spacing : ℝ
  production : ℝ
  turnover : ℝ
  whiteKill : D p → ℝ
  rateLimit : Fin 3 → ℝ
  dailyLimit : Fin 3 → ℝ
  pillSize : Bool → ℝ
  restDays : Nat
structure Plan (p : Parameter) where
  dose : D p → T p → ℝ
  concentration : D p → T p → ℝ
  effective : D p → T p → ℝ
  enabled : D p → T p → Bool
  logPopulation : Q p → T p → K p → ℝ
  certificate : K p → Bool
  white : T p → ℝ
  subtype : Bool → T p → ℝ
  whiteLevel : T p → Level p → Bool
  selectedConcentration : D p → T p → K p → ℝ
  exposure : D p → T p → ℝ
  pillOne : T p → Nat
  pillThree : T p → Nat
  rest : M p → Bool
abbrev Value (_ : Parameter) := ℝ
private def bit (b : Bool) : ℝ := if b then 1 else 0
private def bloodFloor {p : Parameter} (d : Input p) : ℝ :=
  min (d.threshold false/d.fraction false) (d.threshold true/d.fraction true)
private def drugDynamics {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ a, x.concentration a 0 = 0 ∧ ∀ t, let c := x.concentration a t
         let e := x.effective a t; let z := bit (x.enabled a t)
         0 ≤ x.dose a t ∧ 0 ≤ c ∧ c ≤ d.concentrationLimit a ∧
         0 ≤ e ∧ c-d.effectiveThreshold a ≤ e ∧ e ≤ d.concentrationLimit a*z ∧
         e ≤ c-d.effectiveThreshold a+d.concentrationLimit a*(1-z)) ∧
  (∀ t u : T p, t.val+1 = u.val → ∀ a,
    x.concentration a u = x.concentration a t-d.step*d.elimination a*x.concentration a t+x.dose a t/d.volume) ∧
  (∀ q k, x.logPopulation q 0 k = logPos (d.initial q k) ∧
    x.logPopulation q (Fin.last p.steps) k ≤ logPos d.surgerySize +
      logPos (d.initial q k/(∑ v, d.initial v k)) + logPos (d.surgeryAsymptotic q)*(1-bit (x.certificate k)) ∧
    ∀ t u : T p, t.val+1 = u.val → x.logPopulation q u k = x.logPopulation q t k+d.step*(
      d.growth*(logPos (d.asymptotic q k)-x.logPopulation q t k) -
      ∑ a, d.kill a q * Real.exp (-d.decay a q*((t.val : ℝ)*d.step)) * x.effective a t)) ∧
  1-d.failure ≤ ∑ k, d.probability k * bit (x.certificate k)
private def blood {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  let floor := bloodFloor d
  x.white 0 = d.initialWhite ∧
  (∀ t, 0 ≤ x.white t ∧ floor ≤ x.white t ∧ x.white t ≤ d.initialWhite ∧
    ∀ b, 0 ≤ x.subtype b t ∧ d.threshold b ≤ x.subtype b t ∧ x.subtype b t = d.fraction b*x.white t) ∧
  (∀ t : T p, if d.delay ≤ t.val ∧ t.val < p.steps then
    (∑ g, bit (x.whiteLevel t g)) = 1 ∧
    (let center := floor + (∑ g : K p, ((g.val : ℝ)+1)*d.spacing*bit (x.whiteLevel t g.succ));
     -d.spacing/2 ≤ x.white t-center ∧ x.white t-center ≤ d.spacing/2) ∧
    (∀ a, x.exposure a t = (∑ g : K p, (floor+((g.val : ℝ)+1)*d.spacing)*x.selectedConcentration a t g) ∧
      ∀ g, let v := x.selectedConcentration a t g; let z := bit (x.whiteLevel t g.succ)
           0 ≤ v ∧ v ≤ d.concentrationLimit a*z ∧
           ∀ prev : T p, prev.val+d.delay = t.val →
             v ≤ x.concentration a prev ∧ x.concentration a prev+d.concentrationLimit a*(z-1) ≤ v)
    else (∀ g, x.whiteLevel t g = false) ∧ (∀ a, x.exposure a t = 0 ∧ ∀ g, x.selectedConcentration a t g = 0)) ∧
  ∀ t u : T p, t.val+1 = u.val →
    x.white u = x.white t+d.step*(d.production-d.turnover*x.white t -
      (if d.delay ≤ t.val then ∑ a, d.whiteKill a*x.exposure a t else 0))
private def schedule {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ k : Fin 3, (∀ t, x.dose (.inl k) t ≤ d.rateLimit k) ∧
    ∀ m, (∑ t : T p, if d.day t = m then x.dose (.inl k) t else 0) ≤
      d.dailyLimit k * (if k = 1 then 1-bit (x.rest m) else 1)) ∧
  (∀ t, if d.meal t then
    x.dose (.inl 0) t = d.pillSize false*(x.pillOne t : ℝ) ∧
    x.dose (.inl 2) t = d.pillSize true*(x.pillThree t : ℝ)
    else x.dose (.inl 0) t = 0 ∧ x.pillOne t = 0 ∧ x.dose (.inl 2) t = 0) ∧
  ∀ m : M p, (∑ n : M p, if m.val ≤ n.val ∧ n.val ≤ m.val+d.restDays then 1-bit (x.rest n) else 0) ≤ 1

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => 0 < p.steps ∧ 0 < p.days ∧ 0 < p.cells ∧ 0 < d.volume ∧ 0 < d.step ∧
    0 < d.spacing ∧ 0 < d.initialWhite ∧ 0 < d.surgerySize ∧ d.delay ≤ p.steps ∧
    0 ≤ d.failure ∧ d.failure ≤ 1 ∧ (∀ b, 0 < d.fraction b ∧ d.fraction b ≤ 1 ∧ 0 < d.pillSize b) ∧
    (∀ k, 0 ≤ d.probability k ∧ d.probability k ≤ d.probability 0) ∧ (∑ k, d.probability k) = 1 ∧
    (∀ k q, 0 ≤ d.heterogeneity k q) ∧ Function.Injective d.heterogeneity ∧
    (∀ q, 0 < d.surgeryAsymptotic q ∧ ∀ k, 0 < d.initial q k ∧ 0 < d.asymptotic q k) ∧
    (∀ a q, 0 ≤ d.kill a q) ∧ (∀ m, ∃ t, d.day t = m)
  feasible := fun d x => drugDynamics d x ∧ blood d x ∧ schedule d x
  observe := fun _ x => x
  value := fun _ x => ∑ q, x.logPopulation q (Fin.last p.steps) 0
  sense := .min
end
end WholeReference
