import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  years : Nat
  extraPartitions : Nat

abbrev Risk := Fin 2
abbrev Health := Fin 14
abbrev Queue := Fin 5   -- unscreened, awaiting results, awaiting care, monitored, treated
abbrev Staff := Fin 4
abbrev Site := Fin 3
abbrev Month (p : Parameter) := Fin (12*p.years)
abbrev Boundary (p : Parameter) := Fin (12*p.years+1)
abbrev Bucket (p : Parameter) := Fin (p.extraPartitions+1)
structure Input (p : Parameter) where
  utility : Health → ℝ
  initial : Queue → Risk → Health → ℝ
  arrival : Risk → Health → Month p → ℝ
  untreated : Risk → Health → Health → ℝ
  treated : Risk → Health → Health → ℝ
  alpha : ℝ
  beta : ℝ
  treatmentShare : Health → ℝ
  screeningCost : Health → ℝ
  stateCost : Queue → Health → ℝ
  wage : Staff → ℝ
  budget : Fin p.years → ℝ
  applies : Staff → Site → Bool
  resource : Staff → Site → ℝ
  perService : Staff → Site → ℝ
  serviceProbability : Site → ℝ
  serviceStandard : Site → ℝ
  logLoss : Site → ℝ
  monitoringWork : Health → ℝ
  treatmentWork : Health → ℝ
  bigM : ℝ

structure Plan (p : Parameter) where
  population : Queue → Risk → Health → Boundary p → ℝ
  results : Risk → Health → Month p → ℝ
  newCare : Risk → Health → Month p → ℝ
  proxy : Risk → Health → Month p → ℝ
  screening : Risk → Month p → ℝ
  staff : Staff → Site → Nat

structure Decision (p : Parameter) extends Plan p where
  partition : Risk → Health → Month p → Bucket p

abbrev Value (_ : Parameter) := ℝ
def popBound {p : Parameter} (d : Input p) (r : Risk) (t : Boundary p) :=
  (∑ q, ∑ i, d.initial q r i) + ∑ m : Month p, if m.val < t.val then ∑ i, d.arrival r i m else 0

-- For 0<a<1 the increasing partial sums below have supremum -log(1-a).
def logCoefficient (a loss : ℝ) : Prop :=
  IsLUB (Set.range fun k : Nat => ∑ n ∈ Finset.range k, a^(n+1)/(n+1 : ℝ)) loss

def stochastic (matrix : Risk → Health → Health → ℝ) : Prop :=
  ∀ r i, (∑ j, matrix r i j) = 1 ∧ (∀ j, 0 ≤ matrix r i j) ∧
    (i = 13 → matrix r i 13 = 1)

def legal {p : Parameter} (d : Input p) : Prop :=
  stochastic d.untreated ∧ stochastic d.treated ∧ d.utility 13 = 0 ∧
  0 < d.alpha*d.beta ∧ d.alpha*d.beta ≤ 1 ∧
  (∀ s, 0 < d.serviceProbability s ∧ d.serviceProbability s < 1 ∧ 0 < d.serviceStandard s ∧
    logCoefficient (d.serviceProbability s) (d.logLoss s)) ∧
  (∀ k s, d.applies k s = true → 0 < d.perService k s) ∧
  (∀ r t, 2*(d.alpha*d.beta)*popBound d r t + 1 ≤ d.bigM)

def transitions {p : Parameter} (d : Input p) (x : Plan p) (r : Risk) (t : Month p) (i : Health) : Prop :=
  let state := fun q h => x.population q r h t.castSucc
  let next := fun q => x.population q r i t.succ
  let U := fun j => d.untreated r j i
  let D := fun j => d.treated r j i
  let V := fun j => x.proxy r j t
  let R := fun j => x.results r j t
  let ID := fun j => d.treatmentShare j * x.newCare r j t
  let IM := fun j => (1-d.treatmentShare j) * x.newCare r j t
  next 0 = (∑ j : Health, if j.val ≤ 6 then U j*(state 0 j-V j) else 0) + d.arrival r i t + R 0 * U 0 ∧
  next 1 = (∑ j : Health, U j * (state 1 j + (if j.val ≤ 6 then V j else state 0 j) - R j)) ∧
  next 2 = (∑ j : Health, if j.val = 0 then 0 else U j*(R j+state 2 j-IM j)-D j*ID j) ∧
  next 3 = (∑ j : Health, if j.val = 0 then 0 else U j*(state 3 j+IM j)-D j*d.treatmentShare j*state 3 j) ∧
  next 4 = (∑ j : Health, if j.val = 0 then 0 else D j*(state 4 j+d.treatmentShare j*state 3 j+ID j)) ∧
  0 ≤ R i ∧ 0 ≤ x.newCare r i t ∧ 0 ≤ IM i ∧ 0 ≤ ID i ∧ 0 ≤ V i ∧
  (if i.val ≤ 6 then R i ≤ state 1 i + V i else if i.val < 13 then R i ≤ state 1 i + state 0 i else R i = 0) ∧
  (if i.val = 0 ∨ i.val = 13 then x.newCare r i t = 0 else x.newCare r i t ≤ state 2 i + R i)

def envelope {p : Parameter} (d : Input p) (x : Decision p) (r : Risk) (i : Health) (t : Month p) (b : Bucket p) : Prop :=
  let γ := d.alpha*d.beta
  let upper := popBound d r t.castSucc
  let a := b.val * upper / (p.extraPartitions+1 : ℝ)
  let c := (b.val+1 : ℝ) * upper / (p.extraPartitions+1 : ℝ)
  let flag : ℝ := if x.partition r i t = b then 1 else 0
  let relax := d.bigM*(1-flag)
  let u := x.population 0 r i t.castSucc
  let v := x.proxy r i t
  let s := x.screening r t
  a*flag ≤ u ∧ u ≤ upper + (c-upper)*flag ∧ γ*a*s-relax ≤ v ∧ v ≤ γ*c*s+relax ∧
    γ*c*s + γ*u - γ*c-relax ≤ v ∧ v ≤ γ*a*s + γ*u - γ*a+relax

def work {p : Parameter} (d : Input p) (x : Plan p) (s : Site) (t : Month p) : ℝ :=
  ∑ r, ∑ i : Health, if i.val = 13 then 0 else
    if s = 0 then (if i.val ≤ 6 then x.proxy r i t else x.population 0 r i t.castSucc)
    else if s = 1 then x.results r i t else
      d.monitoringWork i * x.population 3 r i t.castSucc + d.treatmentWork i * x.population 4 r i t.castSucc

def careCost {p : Parameter} (d : Input p) (x : Plan p) (t : Month p) : ℝ :=
  ∑ r, ∑ i : Health, if i.val = 13 then 0 else
    d.screeningCost i * (if i.val ≤ 6 then x.proxy r i t else x.population 0 r i t.castSucc) +
    ∑ q, d.stateCost q i*x.population q r i t.castSucc

def feasible {p : Parameter} (d : Input p) (x : Decision p) : Prop :=
  (∀ k s, 1 ≤ x.staff k s) ∧ (∀ q r i, x.population q r i 0 = d.initial q r i) ∧
  (∀ q r i t, 0 ≤ x.population q r i t ∧ x.population q r i t ≤ popBound d r t) ∧
  (∀ r t, 0 ≤ x.screening r t ∧ x.screening r t ≤ 1) ∧
  (∀ r t i, transitions d x.toPlan r t i ∧ ∀ b, envelope d x r i t b) ∧
  (∀ y : Fin p.years, (∑ t : Month p, if t.val/12 = y.val then careCost d x.toPlan t else 0) +
    12*(∑ k, ∑ s, d.wage k*x.staff k s) ≤ d.budget y) ∧
  (∀ k s t, d.applies k s = true → work d x.toPlan s t ≤
    d.resource k s / d.perService k s * x.staff k s - d.logLoss s / d.serviceStandard s)

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Decision p
  accepts := legal
  feasible := feasible
  observe := fun _ x => x.toPlan
  value := fun d x => ∑ t, ∑ r, ∑ i, d.utility i * ∑ q, x.population q r i (Fin.castSucc (t : Month p))
  sense := .max

end
end WholeReference
