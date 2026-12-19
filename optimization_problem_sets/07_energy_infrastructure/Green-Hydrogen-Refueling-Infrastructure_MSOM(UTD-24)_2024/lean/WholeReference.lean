import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

structure Parameter where
  sites : Nat
  nodes : Nat
  lines : Nat
  trips : Nat
  routes : Nat
abbrev I (p : Parameter) := Fin p.sites
abbrev N (p : Parameter) := Fin p.nodes
abbrev L (p : Parameter) := Fin p.lines
abbrev T (p : Parameter) := Fin p.trips
abbrev R (p : Parameter) := Fin p.routes
structure Input (p : Parameter) where
  roundTrip : (i j : I p) → i ≠ j → T p
  distance : I p → I p → ℝ
  tolerance : ℝ
  candidate : T p → R p → Bool
  needs : T p → R p → I p → Bool
  applicable : I p → T p → Bool
  tripOrigin : T p → I p
  length : R p → ℝ
  fallback : T p → ℝ
  volume : T p → ℝ
  unmetWeight : T p → ℝ
  siteCoeff : R p → I p → ℝ
  requiredService : ℝ
  siteLimit : I p → ℝ
  mean : I p → I p → ℝ
  threshold : I p → ℝ
  covariance : I p → I p → I p → ℝ
  covarianceRoot : I p → I p → I p → ℝ
  sender : L p → N p
  receiver : L p → N p
  susceptance : L p → ℝ
  renewableLimit : N p → ℝ
  timeScale : ℝ
  conversion : ℝ
  operatingFactor : ℝ
  bigM : ℝ
  siteCost : I p → ℝ
  powerCost : N p → ℝ
  lineCost : L p → ℝ
  renewableCost : N p → ℝ
  importCost : N p → ℝ
  transportCost : N p → I p → ℝ
structure Plan (p : Parameter) where
  opened : I p → Bool
  cover : I p → I p → Bool
  reaches : I p → Bool
  jointOpen : I p → Bool
  pair : I p → I p → I p → Bool
  triple : I p → I p → I p → Bool
  fraction : I p → ℝ
  capacity : I p → ℝ
  demand : I p → ℝ
  alpha : I p → ℝ
  beta : I p → ℝ
  chosen : T p → R p → Bool
  fallback : T p → Bool
  served : T p → R p → ℝ
  project : N p → ℝ
  renewable : N p → ℝ
  imported : N p → ℝ
  consumed : N p → ℝ
  angle : N p → ℝ
  flow : L p → ℝ
  lineCapacity : L p → ℝ
  shipped : N p → I p → ℝ
  routeValue : T p → ℝ
  dual : R p → I p → ℝ
  activeDual : R p → I p → ℝ
abbrev Value (_ : Parameter) := ℝ
private def bit (b : Bool) : ℝ := if b then 1 else 0
private def lengthChosen {p : Parameter} (d : Input p) (x : Plan p) (t : T p) : ℝ :=
  (∑ r, d.length r * bit (x.chosen t r)) + d.fallback t * bit (x.fallback t)
private def moment {p : Parameter} (d : Input p) (x : Plan p) (i : I p) : ℝ :=
  ∑ j, d.mean i j * bit (x.triple i j j)
private def cone (squared radius : ℝ) : Prop := 0 ≤ radius ∧ squared ≤ radius^2

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => (∀ i j k, d.covariance i j k =
    ∑ h, d.covarianceRoot i h j * d.covarianceRoot i h k) ∧ 0 ≤ d.bigM
  feasible := fun d x =>
    (∀ i, 0 ≤ x.fraction i ∧ x.fraction i ≤ 1 ∧ x.fraction i ≤ bit (x.opened i) ∧
      x.cover i i = x.opened i ∧
      d.threshold i * bit (x.reaches i) ≤ (∑ j, d.mean i j * bit (x.cover i j)) ∧
      (∑ j, d.mean i j * bit (x.cover i j)) ≤ (∑ j, d.mean i j) * bit (x.reaches i) + d.threshold i ∧
      x.jointOpen i = (x.opened i && x.reaches i) ∧
      cone ((x.fraction i-x.beta i)^2+(2*x.alpha i)^2) (x.fraction i+x.beta i) ∧
      cone ((1-x.fraction i-x.beta i)^2 +
        (∑ h, (2*(∑ j, d.covarianceRoot i h j * bit (x.cover i j)))^2)) (1-x.fraction i+x.beta i) ∧
      x.alpha i = moment d x i - d.threshold i*bit (x.jointOpen i) ∧
      x.beta i = (∑ j, ∑ k, (d.covariance i j k*bit (x.pair i j k) + d.mean i j*d.mean i k*bit (x.triple i j k))) +
        (d.threshold i)^2*bit (x.jointOpen i)-2*d.threshold i*moment d x i ∧
      0 ≤ x.demand i ∧ 0 ≤ x.capacity i ∧ x.demand i ≤ x.capacity i ∧ x.capacity i ≤ d.siteLimit i * bit (x.opened i)) ∧
    (∀ i j (h : i ≠ j),
      let t := d.roundTrip i j h
      lengthChosen d x t + d.fallback t * (bit (x.cover i j)-1) ≤ (1+d.tolerance)*d.distance i j ∧
      (1+d.tolerance)*d.distance i j ≤ lengthChosen d x t + d.fallback t * bit (x.cover i j)) ∧
    (∀ i j k, x.pair i j k = (x.cover i j && x.cover i k) ∧ x.triple i j k = (x.jointOpen i && x.cover i j && x.cover i k)) ∧
    (∀ t r, (d.candidate t r = false → x.chosen t r = false ∧ x.served t r = 0) ∧
      (d.candidate t r = true → 0 ≤ x.served t r ∧ ∀ i, d.applicable i t = true →
        x.served t r ≤ x.fraction i ∧ x.served t r ≤ bit (x.chosen t r) ∧
        x.fraction i + bit (x.chosen t r)-1 ≤ x.served t r)) ∧
    (∀ i, x.demand i = (∑ t, ∑ r, d.volume t*d.siteCoeff r i*x.served t r) ∧ x.demand i = ∑ n, x.shipped n i) ∧
    d.requiredService * (∑ t, (1-x.fraction (d.tripOrigin t))*d.unmetWeight t*d.volume t) ≤
      (1-d.requiredService)*(∑ t, d.volume t * ∑ r, d.length r*x.served t r) ∧
    (∀ l, x.flow l = d.susceptance l*(x.angle (d.sender l)-x.angle (d.receiver l)) ∧
      0 ≤ x.lineCapacity l ∧ -(x.lineCapacity l) ≤ x.flow l ∧ x.flow l ≤ x.lineCapacity l) ∧
    (∀ n, (∑ l, if d.sender l = n then x.flow l else 0) + x.consumed n =
      (∑ l, if d.receiver l = n then x.flow l else 0) + x.renewable n + x.imported n ∧
      0 ≤ x.consumed n ∧ x.consumed n ≤ x.project n ∧ 0 ≤ x.project n ∧
      0 ≤ x.renewable n ∧ x.renewable n ≤ d.renewableLimit n ∧ 0 ≤ x.imported n ∧
      d.timeScale*x.consumed n = d.conversion*(∑ i, x.shipped n i) ∧ ∀ i, 0 ≤ x.shipped n i) ∧
    (∀ t, (∑ r, bit (x.chosen t r)) + bit (x.fallback t) = 1 ∧ x.routeValue t ≤ d.fallback t ∧
      lengthChosen d x t ≤ x.routeValue t - (∑ r, ∑ i,
        if d.candidate t r && d.needs t r i then x.activeDual r i else 0)) ∧
    (∀ t r, d.candidate t r = true → x.routeValue t -
      (∑ i, if d.needs t r i then x.dual r i else 0) ≤ d.length r ∧
      ∀ i, d.needs t r i = true → bit (x.chosen t r) ≤ bit (x.opened i) ∧
        0 ≤ x.dual r i ∧ 0 ≤ x.activeDual r i ∧ x.activeDual r i ≤ x.dual r i ∧
        x.activeDual r i ≤ d.bigM*bit (x.opened i) ∧ x.dual r i-d.bigM*(1-bit (x.opened i)) ≤ x.activeDual r i) ∧
    (∀ r i, (∀ t, ¬(d.candidate t r = true ∧ d.needs t r i = true)) → x.dual r i = 0 ∧ x.activeDual r i = 0)
  observe := fun _ x => x
  value := fun d x => (∑ i, d.siteCost i*x.capacity i) + (∑ n, d.powerCost n*x.project n) +
    (∑ l, d.lineCost l*x.lineCapacity l) + d.operatingFactor*d.timeScale *
    (∑ n, (d.renewableCost n*x.renewable n + d.importCost n*x.imported n)) +
    d.operatingFactor*(∑ n, ∑ i, d.transportCost n i*x.shipped n i)
  sense := .min
end
end WholeReference
