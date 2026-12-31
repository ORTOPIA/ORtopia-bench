import Parameterized
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/- Two sites and two round trips. Both sites apply to the first trip.
The reference links shares on explicit routes only. The submitted model
also gives the selected fallback one common share. Its upper bound at
the closed site and lower bound at the open site are incompatible.
The mismatch survives every assignment of the seven extra parameters. -/
namespace SharedFallback
open WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

abbrev p : Parameter := ⟨2,1,0,2,1⟩
def data : Input p where
  roundTrip := fun i _ _ => i
  distance := fun i j => if i = j then 0 else 1
  tolerance := 0
  candidate := fun _ _ => true
  needs := fun _ _ i => decide (i = 1)
  applicable := fun i t => decide (i = 1 ∨ t = 0)
  tripOrigin := fun t => t
  length := fun _ => 2
  fallback := fun _ => 2
  volume := fun _ => 1
  unmetWeight := fun _ => 1
  siteCoeff := fun _ i => if i = 1 then 1 else 0
  requiredService := 1/2
  siteLimit := fun _ => 1
  mean := fun _ _ => 0
  threshold := fun _ => 1
  covariance := fun _ _ _ => 0
  covarianceRoot := fun _ _ _ => 0
  sender := fun _ => 0
  receiver := fun _ => 0
  susceptance := fun _ => 1
  renewableLimit := fun _ => 1
  timeScale := 1
  conversion := 1
  operatingFactor := 1
  bigM := 10
  siteCost := fun _ => 1
  powerCost := fun _ => 1
  lineCost := fun _ => 1
  renewableCost := fun _ => 1
  importCost := fun _ => 1
  transportCost := fun _ _ => 1

def plan : Plan p where
  opened := fun i => decide (i = 1)
  cover := fun i j => decide (i = 1 ∧ j = 1)
  reaches := fun _ => false
  jointOpen := fun _ => false
  pair := fun i j k => decide (i = 1 ∧ j = 1 ∧ k = 1)
  triple := fun _ _ _ => false
  fraction := fun i => if i = 1 then 1 else 0
  capacity := fun i => if i = 1 then 1 else 0
  demand := fun i => if i = 1 then 1 else 0
  alpha := fun _ => 0
  beta := fun _ => 0
  chosen := fun t _ => decide (t = 1)
  fallback := fun t => decide (t = 0)
  served := fun t _ => if t = 1 then 1 else 0
  project := fun _ => 1
  renewable := fun _ => 1
  imported := fun _ => 0
  consumed := fun _ => 1
  angle := fun _ => 0
  flow := fun _ => 0
  lineCapacity := fun _ => 0
  shipped := fun _ i => if i = 1 then 1 else 0
  routeValue := fun _ => 2
  dual := fun _ _ => 0
  activeDual := fun _ _ => 0

-- The reference uses private helpers. This spelling is for reduction only.
-- Lean checks definitional equality to the imported feasible predicate.
private def bit (b : Bool) : ℝ := if b then 1 else 0
private def lengthChosen {p : Parameter} (d : Input p) (x : Plan p) (t : T p) : ℝ :=
  (∑ r, d.length r * bit (x.chosen t r)) + d.fallback t * bit (x.fallback t)
private def moment {p : Parameter} (d : Input p) (x : Plan p) (i : I p) : ℝ :=
  ∑ j, d.mean i j * bit (x.triple i j j)
private def cone (squared radius : ℝ) : Prop := 0 ≤ radius ∧ squared ≤ radius^2

private def spelled {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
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

theorem admitted : (model p).accepts data := by
  norm_num [model, data, p]

theorem feasible : (model p).feasible data plan := by
  change spelled data plan
  norm_num [spelled, plan, data, p, bit, lengthChosen, moment, cone,
    I, N, L, R, T, Fin.sum_univ_one, Fin.sum_univ_two, Fin.forall_fin_succ]

def pairOf (t : T p) : I p × I p := (t, if t = 0 then 1 else 0)
theorem compatible : externalInputs p data pairOf (fun _ _ => 2)
    (fun _ => data.length) (fun _ => data.siteCoeff) (fun _ _ => 0)
    1 (fun _ _ => 0) := by
  norm_num [externalInputs, pairOf, data, p, Fin.forall_fin_succ]

theorem separation :
    ∀ a b c e f g h, ¬ samePairs p data a b c e f g h := by
  intro a b c e f g h same
  obtain ⟨x,hx,ho,_⟩ := ((same admitted).2 plan ((model p).value data plan)).mpr
    ⟨plan, feasible, rfl, rfl⟩
  have common := hx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have upper := (common 0 0 rfl).1
  have lower := (common 1 0 rfl).2.2
  unfold observed at ho
  rw [ho] at upper lower
  norm_num [plan, p] at upper lower
  linarith only [upper,lower]

end
end SharedFallback
#print axioms SharedFallback.admitted
#print axioms SharedFallback.feasible
#print axioms SharedFallback.compatible
#print axioms SharedFallback.separation

theorem checkedFamilySeparation :
    ∃ p : GParam, ∃ d : GInput p, (WholeReference.model p).accepts d ∧
      (∃ a b c e f g h, externalInputs p d a b c e f g h) ∧
      ∀ a b c e f g h, ¬ samePairs p d a b c e f g h :=
  ⟨SharedFallback.p, SharedFallback.data, SharedFallback.admitted,
    ⟨_, _, _, _, _, _, _, SharedFallback.compatible⟩, SharedFallback.separation⟩
#print axioms checkedFamilySeparation

theorem extensionWitness :
  ∃ p : GParam, ∃ d : GInput p, (WholeReference.model p).accepts d ∧ ∃ aux0 aux1 aux2 aux3 aux4 aux5 aux6, externalInputs p d aux0 aux1 aux2 aux3 aux4 aux5 aux6 ∧ ¬ samePairs p d aux0 aux1 aux2 aux3 aux4 aux5 aux6 :=
  by
    obtain ⟨p,d,h,⟨a,b,c,e,f,g,k,ok⟩,ne⟩ := checkedFamilySeparation
    exact ⟨p,d,h,a,b,c,e,f,g,k,ok,ne a b c e f g k⟩
#print axioms extensionWitness
