import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

structure Parameter where
  counties : Nat
  horizon : Nat
  facilityCap : Nat
abbrev C (p : Parameter) := Fin p.counties
abbrev T (p : Parameter) := Fin (p.horizon+1)
abbrev J (p : Parameter) := Fin p.facilityCap
structure State where
  susceptible : ℝ
  prescription : ℝ
  illicit : ℝ
  addiction : ℝ
  recovery : ℝ
  deceased : ℝ
private def positiveState (s : State) : Prop :=
  0 ≤ s.susceptible ∧ 0 ≤ s.prescription ∧ 0 ≤ s.illicit ∧ 0 ≤ s.addiction ∧ 0 ≤ s.recovery ∧ 0 ≤ s.deceased
structure Input (p : Parameter) where
  initial : State
  existing : C p → Nat
  budget : T p → ℝ
  low : C p → T p → ℝ
  high : C p → T p → ℝ
  perFacilityMinimum : ℝ
  maxReduction : ℝ
  perPatient : ℝ
  step : ℝ
  epsilon : ℝ
  delta : ℝ
  alpha : ℝ
  gamma : ℝ
  beta : ℝ
  phi : ℝ
  sigma : ℝ
  zeta : ℝ
  mu : ℝ
  deathWeight : ℝ
  addictionWeight : ℝ
  priorityWeight : ℝ
  sviWeight : ℝ
  populationWeight : ℝ
  excessWeight : ℝ
  priorityCost : C p → ℝ
  sviCost : C p → ℝ
  populationCost : C p → ℝ
structure Plan (p : Parameter) where
  facilities : C p → Nat
  money : C p → T p → ℝ
  excess : ℝ
  inverse : C p → ℝ
  choose : C p → J p → Bool
  link : C p → J p → ℝ
  relaxedSpend : C p → T p → ℝ
  state : T p → State
abbrev Value (_ : Parameter) := ℝ
private def bit (b : Bool) : ℝ := if b then 1 else 0
private def number {p : Parameter} (j : J p) : ℝ := (j.val : ℝ)+1
private def evolution {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  x.state 0 = d.initial ∧ (∀ t, positiveState (x.state t)) ∧
  ∀ t u : T p, t.val+1 = u.val →
    let a := x.state t
    let b := x.state u
    let extra := (∑ i, (x.money i t-(d.existing i : ℝ)*x.relaxedSpend i t))/d.perPatient
    b.susceptible = a.susceptible + (d.epsilon*a.prescription+d.delta*a.recovery-d.alpha*a.susceptible)*d.step ∧
    b.prescription = a.prescription + (d.alpha*a.susceptible-(d.epsilon+d.gamma+d.beta)*a.prescription)*d.step ∧
    b.illicit = a.illicit + (d.beta*a.prescription-d.phi*a.illicit)*d.step ∧
    b.addiction = a.addiction + (d.gamma*a.prescription+d.sigma*a.recovery+d.phi*a.illicit-
      d.zeta*a.addiction-extra-d.mu*a.addiction)*d.step ∧
    b.recovery = a.recovery + (d.zeta*a.addiction+extra-(d.delta+d.sigma)*a.recovery)*d.step ∧
    b.deceased = a.deceased + d.mu*a.addiction*d.step

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => 0 < p.facilityCap ∧ 0 < d.perPatient ∧ positiveState d.initial ∧
    (∀ i t, d.low i t ≤ d.high i t)
  feasible := fun d x =>
    let invCap : ℝ := 1/(p.facilityCap : ℝ)
    evolution d x ∧ 0 ≤ x.excess ∧ (∑ i, (x.facilities i : ℝ))-(p.facilityCap : ℝ) ≤ x.excess ∧
    (∀ t, (∑ i, x.money i t) ≤ d.budget t) ∧
    (∀ i, let z := x.inverse i
          1 ≤ x.facilities i ∧ d.existing i ≤ x.facilities i ∧ x.facilities i ≤ p.facilityCap ∧
          invCap ≤ z ∧ z ≤ 1 ∧
          (x.facilities i : ℝ) = (∑ j : J p, number (p := p) j * bit (x.choose i j)) ∧
          (∑ j, bit (x.choose i j)) ≤ 1 ∧ (∑ j : J p, number (p := p) j * x.link i j) = 1 ∧
          (∀ j, let q := bit (x.choose i j)
                let o := x.link i j
                0 ≤ o ∧ o ≤ 1 ∧ invCap*q ≤ o ∧ q+z-1 ≤ o ∧ o ≤ q ∧ o ≤ z+invCap*q-invCap) ∧
          (∀ t u : T p, t.val+1 = u.val → x.money i t - x.money i u ≤ d.maxReduction) ∧
          ∀ t, let m := x.money i t
               let r := x.relaxedSpend i t
               let lo := d.low i t
               let hi := d.high i t
               0 ≤ m ∧ lo ≤ m ∧ m ≤ hi ∧ 0 ≤ r ∧ d.perFacilityMinimum ≤ r ∧
               lo*z+invCap*m-invCap*lo ≤ r ∧ hi*z+m-hi ≤ r ∧
               r ≤ hi*z+invCap*m-invCap*hi ∧ r ≤ m+lo*z-lo)
  observe := fun _ x => x
  value := fun d x =>
    d.deathWeight*(x.state (Fin.last p.horizon)).deceased +
    d.addictionWeight*(∑ t, (x.state t).addiction) +
    d.priorityWeight*(∑ i, d.priorityCost i*(x.facilities i : ℝ)) +
    d.sviWeight*(∑ i, d.sviCost i*(x.facilities i : ℝ)) +
    d.populationWeight*(∑ t, ∑ i, d.populationCost i*x.money i t) + d.excessWeight*x.excess
  sense := .min
end
end WholeReference
