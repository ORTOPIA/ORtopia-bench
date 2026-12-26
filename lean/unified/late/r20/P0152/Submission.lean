import InputContract
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
open scoped BigOperators
open WholeReference
namespace Manuscript

-- Actual trips use the positive slots i.succ. Slot i.castSucc is its predecessor.
def minutes {p : GParam} (d : GInput p) (x : Decision p) (k : Bus p) (i : Trip p k) :=
  let ac := x.arc k i
  (∑ h : Depot p, ∑ q : Rider p,
    (d.travel (.inl h) (.inr q)*bit (ac (.inl h) (.inr q)) +
    d.travel (.inr q) (.inl h)*bit (ac (.inr q) (.inl h)))) +
  ∑ q : Rider p, ∑ r : Rider p, d.travel (.inr q) (.inr r)*bit (ac (.inr q) (.inr r))
def useEnergy {p : GParam} (d : GInput p) (x : Decision p) (k : Bus p) (i : Trip p k) :=
  let a := d.alphaPerHour k/60
  let b := d.betaPerHour k/60
  let ac := x.arc k i
  (∑ h : Depot p, ∑ q : Rider p,
    (a*d.bodyMass k+b)*bit (ac (.inl h) (.inr q))*d.travel (.inl h) (.inr q)) +
  ∑ q : Rider p, ∑ j : Node p,
    (a*(d.paxMass*x.load k i (.inr q) j+d.bodyMass k*bit (ac (.inr q) j))+
    b*bit (ac (.inr q) j))*d.travel (.inr q) j

def first {p : GParam} (d : GInput p) (x : Decision p) (k : Bus p) :=
  x.dispatch k 0 = false ∧ x.charge k 0 = 0 ∧ x.arrSOC k 0 = d.high k ∧
  (∀ h, (x.ends k 0 h = true ↔ h = d.initial k) ∧ x.time k 0 (.inl h) = 0) ∧
  (∀ q, x.assignment k 0 q = false ∧ x.time k 0 (.inr q) = 0) ∧ (∀ n m, x.arc k 0 n m = false)

def charging {p : GParam} (d : GInput p) (x : Decision p) (k : Bus p) (i : Trip p k) :=
  let c := x.charge k i
  let h := bit (x.chargerFlag k i)
  let diff := d.battery k * (d.high k - x.arrSOC k i) / d.rate k - c
  0 ≤ c ∧ 0 ≤ x.waitTime k i ∧ (∀ e, c ≤ d.bigM*bit (d.charger e)) ∧
  1-h ≤ diff ∧ diff ≤ h + d.bigM*(1-h) ∧ x.waitTime k i ≤ d.bigM*h

def oneTrip {p : GParam} (d : GInput p) (x : Decision p) (k : Bus p) (a : Fin (p.trips k)) :=
  let i := a.succ
  let e := a.castSucc
  let m := d.bigM
  let z := x.assignment k i
  let y := x.ends k i
  let u := bit (x.dispatch k i)
  let ac := x.arc k i
  let t := x.time k i
  let l := x.load k i
  let before := fun h => x.time k e (.inl h)+x.waitTime k e+x.charge k e
  (∑ h, bit (y h)) ≤ u ∧ u ≤ bit (x.vehicle k) ∧ (∑ q, d.people q * bit (z q)) ≤ d.seats k ∧
  (∀ n, 0 ≤ t n ∧ ac n n = false) ∧ (∀ h h', ac (.inl h) (.inl h') = false) ∧
  (∀ q, bit (z q) ≤ u ∧ t (.inr q) ≤ m*bit (z q) ∧
    |(∑ h, d.code h*bit (y h))-d.code (d.destination q)| ≤ m*(1-bit (z q))) ∧
  (∀ h, t (.inl h) ≤ m*bit (y h)) ∧
  (∀ h g, |before h + minutes d x k i - t (.inl g)| ≤ m*(2-bit (x.ends k e h)-bit (y g)) ∧
    t (.inl g)-x.time k e (.inl h) ≤ d.maxInterval) ∧
  soc d k (x.depSOC k i) ∧ soc d k (x.arrSOC k i) ∧
  (i.val = 1 → x.depSOC k i = d.high k) ∧
  0 ≤ minutes d x k i ∧ 0 ≤ useEnergy d x k i ∧
  d.battery k * x.arrSOC k i = d.battery k * x.depSOC k i - useEnergy d x k i ∧
  d.battery k * x.depSOC k i = d.battery k * x.arrSOC k e + d.rate k * x.charge k e ∧
  (∀ q, (∑ n, bit (ac n (.inr q))) = bit (z q) ∧
    (∑ n, bit (ac (.inr q) n)) = ∑ n, bit (ac n (.inr q))) ∧
  (∀ h, |(∑ q, bit (ac (.inl h) (.inr q))) - bit (x.ends k e h)| ≤ m*(1-u) ∧
    |(∑ q, bit (ac (.inr q) (.inl h))) - bit (y h)| ≤ m*(1-u)) ∧
  (∀ q r, x.order q-x.order r+((p.riders : ℝ)+2)*bit (ac (.inr q) (.inr r)) ≤ (p.riders : ℝ)+1 ∧
    |t (.inr r)-t (.inr q)-d.travel (.inr q) (.inr r)| ≤ m*(1-bit (ac (.inr q) (.inr r)))) ∧
  (∀ h q, |t (.inr q)-before h-d.travel (.inl h) (.inr q)| ≤ m*(1-bit (ac (.inl h) (.inr q))) ∧
    |t (.inl h)-t (.inr q)-d.travel (.inr q) (.inl h)| ≤ m*(1-bit (ac (.inr q) (.inl h))) ∧
    l (.inl h) (.inr q) = 0) ∧
  (∀ n r, 0 ≤ l n r ∧ l n r ≤ m*bit (ac n r)) ∧
  (∀ q, (∑ n, l n (.inr q)) + d.people q*(∑ n, bit (ac n (.inr q))) = ∑ n, l (.inr q) n)

end Manuscript

def submitted (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) where
  Raw := fun _ => Decision p
  accepts := fun _ => True
  feasible := fun d x =>
    (∀ q, 0 ≤ x.order q ∧ (∑ k, ∑ i : Fin (p.trips k), bit (x.assignment k i.succ q)) = 1) ∧
    (∀ k, Manuscript.first d x k ∧ soc d k (x.terminal k) ∧
      d.battery k * x.terminal k = d.battery k * x.arrSOC k (Fin.last (p.trips k)) +
        d.rate k * x.charge k (Fin.last (p.trips k))) ∧
    (∀ k i, Manuscript.charging d x k i) ∧ (∀ k a, Manuscript.oneTrip d x k a)
  observe := fun _ x => x.toPlan
  value := fun d x => ∑ k, (d.vehicleCost k * bit (x.vehicle k) + ∑ i : Fin (p.trips k),
    (d.tripCost k*bit (x.dispatch k i.succ) +
      d.cost 0*(∑ q, d.people q*|x.time k i.succ (.inr q)-d.due q*bit (x.assignment k i.succ q)|) +
      d.cost 1*Manuscript.minutes d x k i.succ + d.cost 2*x.charge k i.succ))
  sense := .min
end
