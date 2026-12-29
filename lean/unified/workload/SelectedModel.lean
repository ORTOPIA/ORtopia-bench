import ModelJudge
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.LiminfLimsup

namespace WorkloadDiffusionScopes
open MeasureTheory
open scoped BigOperators ENNReal Classical
noncomputable section
/- Stationary workload problem (16),(18),(25),(26). The ambiguous variance
of the named driver is explicit. The displayed multiplicative coefficient is
retained in both alternatives. Inputs to this conditional scope include the
economic data for the chosen lead times and the nominal demand-rate vectors;
their optimality, scaling and curvature identities are checked below. -/
inductive Driver | standard | namedVariance
structure Parameter where
  classes : Nat
  Sample : Type
  sigma : MeasurableSpace Sample
instance (p : Parameter) : MeasurableSpace p.Sample := p.sigma
abbrev I (p : Parameter) := Fin p.classes
abbrev Vec (p : Parameter) := I p → ℝ
abbrev Process (p : Parameter) := p.Sample → ℝ → ℝ
structure Input (p : Parameter) where
  prices : Set (Vec p)
  demand : Vec p → Vec p
  inverse : Vec p → Vec p
  good : I p → Nat
  lead : Vec p
  service : Vec p
  variation : Vec p
  expedite : Vec p
  unrestricted : Vec p
  fullCapacity : Vec p
  inverseA : I p → I p → ℝ
  limit : ℝ
  law : Measure p.Sample
  noise : Process p
structure Plan where
  drift : ℝ → ℝ
structure Run (p : Parameter) where
  policy : Plan
  work : Process p
  lower : Process p
  upper : Process p
private def dot {p : Parameter} (a b : Vec p) : ℝ := ∑ i, a i*b i
private def revenue {p : Parameter} (d : Input p) (v : Vec p) := dot v (d.inverse v)
private def market {p : Parameter} (d : Input p) : ℝ := ∑ i, d.unrestricted i
private def weight {p : Parameter} (d : Input p) (i : I p) := market d/d.service i
private def rate {p : Parameter} (d : Input p) (i : I p) := d.fullCapacity i/market d
private def capacity {p : Parameter} (d : Input p) :=
  ∑ i, weight d i*rate d i*d.lead i*Real.sqrt (market d)
private def offset {p : Parameter} (d : Input p) :=
  ∑ i, weight d i*(d.unrestricted i-d.fullCapacity i)/Real.sqrt (market d)
private def variance {p : Parameter} (d : Input p) :=
  ∑ i, (1+d.variation i)*(weight d i)^2*rate d i
private def alpha {p : Parameter} (d : Input p) :=
  1 / ∑ i, weight d i*(∑ j, d.inverseA i j*weight d j)
private def expediteCost {p : Parameter} (d : Input p) : ℝ :=
  if h : 0<p.classes then
    let i : I p := ⟨p.classes-1,Nat.sub_lt h (by decide)⟩
    d.expedite i*Real.sqrt (market d)*d.service i/market d
  else 0
private def scaledRevenue {p : Parameter} (d : Input p) (x : Vec p) : ℝ :=
  revenue d (fun i => market d*x i)/market d
private def here {p : Parameter} (d : Input p) : Vec p := fun i => d.unrestricted i/market d
private def shifted {p : Parameter} (v : Vec p) (i : I p) (z : ℝ) : Vec p :=
  fun j => v j+(if j=i then z else 0)
private def matrixA {p : Parameter} (d : Input p) (i j : I p) : ℝ :=
  -1/2*deriv (fun s => deriv (fun t => scaledRevenue d (shifted (shifted (here d) i s) j t)) 0) 0
private def economics {p : Parameter} (d : Input p) : Prop :=
  let feasible := d.demand '' d.prices
  0 < p.classes ∧ 0 ≤ d.limit ∧
  (∀ i, 0≤d.lead i ∧ 0<d.service i ∧ 0≤d.variation i ∧ 0≤d.expedite i ∧
    0<d.unrestricted i ∧ 0<d.fullCapacity i) ∧
  (∀ i j, i≤j → d.expedite j*d.service j ≤ d.expedite i*d.service i) ∧
  ContDiffOn ℝ 1 d.demand d.prices ∧ ContDiffOn ℝ 2 (revenue d) feasible ∧
  (∀ i, BddAbove ((fun v : Vec p => d.demand v i) '' d.prices)) ∧
  BddAbove (revenue d '' feasible) ∧ BddBelow (revenue d '' feasible) ∧
  (∀ v ∈ d.prices, ∀ i j, d.good i=d.good j → d.lead j<d.lead i → v i<v j) ∧
  (∀ v ∈ d.prices, ∀ i, let own := {z : ℝ | Function.update v i z ∈ d.prices}
      StrictAntiOn (fun z => d.demand (Function.update v i z) i) own ∧
      ∃ nullPrice ∈ closure own, Filter.Tendsto (fun z => d.demand (Function.update v i z) i)
        (nhdsWithin nullPrice own) (nhds 0)) ∧
  (∀ v ∈ d.prices, d.inverse (d.demand v)=v) ∧
  (∀ x ∈ feasible, (∀ i, 0≤x i) ∧ d.demand (d.inverse x)=x) ∧
  (∀ x ∈ feasible, ∀ y ∈ feasible, ∀ a ∈ Set.Icc (0:ℝ) 1,
    (fun i => a*x i+(1-a)*y i) ∈ feasible ∧
    (x≠y → 0<a → a<1 → a*revenue d x+(1-a)*revenue d y <
                              revenue d (fun i => a*x i+(1-a)*y i))) ∧
  d.unrestricted ∈ feasible ∧ (∀ x ∈ feasible, revenue d x ≤ revenue d d.unrestricted) ∧
  d.fullCapacity ∈ feasible ∧ (∑ i, d.fullCapacity i/d.service i)=1 ∧
  (∀ x ∈ feasible, (∑ i, x i/d.service i)=1 → revenue d x ≤ revenue d d.fullCapacity) ∧
  (∀ i, HasDerivAt (fun t => scaledRevenue d (shifted (here d) i t)) 0 0) ∧
  (∀ i j, DifferentiableAt ℝ (fun s => deriv (fun t => scaledRevenue d (shifted (shifted (here d) i s) j t)) 0) 0 ∧
    (∑ k, matrixA d i k*d.inverseA k j)=(if i=j then 1 else 0) ∧
    (∑ k, d.inverseA i k*matrixA d k j)=(if i=j then 1 else 0)) ∧
  0<alpha d
private def driverVariance {p : Parameter} (scope : Driver) (d : Input p) : ℝ :=
  match scope with | .standard => 1 | .namedVariance => variance d
-- For every finite set of times and every real linear combination, these
-- are the real and imaginary parts of the characteristic function of
-- independent centered Gaussian increments with the indicated variance.
private def brownian {p : Parameter} (scope : Driver) (d : Input p) : Prop :=
  IsProbabilityMeasure d.law ∧ (∀ t : ℝ, 0≤t → Measurable (fun w => d.noise w t)) ∧
  (∀ᵐ w ∂d.law, d.noise w 0=0 ∧ ContinuousOn (d.noise w) (Set.Ici 0)) ∧
  ∀ n : Nat, ∀ t : Fin (n+1) → ℝ, 0≤t 0 → Monotone t → ∀ a : Fin n → ℝ,
    let x := fun w => ∑ k : Fin n, a k*(d.noise w (t k.succ)-d.noise w (t k.castSucc))
    let v := ∑ k : Fin n, (a k)^2*(t k.succ-t k.castSucc)
    (∫ w, Real.cos (x w) ∂d.law)=Real.exp (-driverVariance scope d*v/2) ∧
    (∫ w, Real.sin (x w) ∂d.law)=0
private def history {p : Parameter} (d : Input p) (t : ℝ) (w : p.Sample) :=
  fun s : ℝ => d.noise w (min t (max 0 s))
private def adapted {p : Parameter} (d : Input p) (x : Process p) : Prop :=
  ∀ t : ℝ, 0≤t → @Measurable _ _ (MeasurableSpace.comap (history d t) inferInstance) _ (fun w => x w t)
private def timeMeasure := StieltjesFunction.id.measure
private def evolution {p : Parameter} (d : Input p) (x : Run p) : Prop :=
  adapted d x.work ∧ adapted d x.lower ∧ adapted d x.upper ∧
  Measurable (fun z : p.Sample × ℝ => x.work z.1 (max 0 z.2)) ∧
  ∀ᵐ w ∂d.law, let W := x.work w
               let L := x.lower w
               let U := x.upper w
               W 0=0 ∧ L 0=0 ∧ U 0=0 ∧
               ContinuousOn W (Set.Ici 0) ∧ ContinuousOn L (Set.Ici 0) ∧ ContinuousOn U (Set.Ici 0) ∧
               MonotoneOn L (Set.Ici 0) ∧ MonotoneOn U (Set.Ici 0) ∧
               (∀ t, 0≤t → 0≤W t ∧ W t≤capacity d ∧
                 W t = -(∫ s in Set.Ioc 0 t, x.policy.drift (W s) ∂timeMeasure) +
                         Real.sqrt (variance d)*d.noise w t + L t-U t) ∧
               -- A continuous increasing regulator can gain only on its
               -- boundary precisely when it is constant on every interval
               -- lying in the open complement of that boundary.
               ∀ a b, 0≤a → a≤b →
                 ((∀ s ∈ Set.Icc a b, 0<W s) → L a=L b) ∧
                 ((∀ s ∈ Set.Icc a b, W s<capacity d) → U a=U b)
private def average {p : Parameter} (d : Input p) (x : Run p) (t : ℝ) : ℝ≥0∞ :=
  (∫⁻ w, (∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (alpha d*(x.policy.drift (x.work w s)+offset d)^2) ∂timeMeasure) +
      ENNReal.ofReal (expediteCost d*x.upper w t) ∂d.law) / ENNReal.ofReal t
def model (scope : Driver) (p : Parameter) : ModelJudge.Model (Input p) Plan ℝ≥0∞ where
  Raw := fun _ => Run p
  accepts := fun d => economics d ∧ brownian scope d
  feasible := fun d x => Measurable x.policy.drift ∧ (∀ v ∈ Set.Icc 0 (capacity d),
      -d.limit ≤ x.policy.drift v ∧ x.policy.drift v≤d.limit) ∧ evolution d x
  observe := fun d x => ⟨fun v => if v ∈ Set.Icc 0 (capacity d) then x.policy.drift v else 0⟩
  value := fun d x => Filter.limsup (average d x) Filter.atTop
  sense := .min
end
end WorkloadDiffusionScopes
