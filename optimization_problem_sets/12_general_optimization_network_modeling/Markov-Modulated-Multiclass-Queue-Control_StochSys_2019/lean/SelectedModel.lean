import ModelJudge
import Mathlib.Probability.Distributions.Gaussian
import Mathlib.Algebra.BigOperators.Fin

namespace BrownianQueue
open scoped BigOperators
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators
structure Parameter where
  classes : Nat
  modes : Nat
  Outcome : Type
  events : MeasurableSpace Outcome
attribute [instance] Parameter.events
abbrev I (p : Parameter) := Fin p.classes
abbrev K (p : Parameter) := Fin p.modes
abbrev V (p : Parameter) := I p → ℝ
abbrev Process (p : Parameter) := ℝ≥0 → p.Outcome → V p
structure Input (p : Parameter) where
  law : Measure p.Outcome
  noise : Process p
  initial : V p
  pi : K p → ℝ
  gen : K p → K p → ℝ
  inverse : K p → K p → ℝ
  arr : I p → K p → ℝ
  srv : I p → K p → ℝ
  abd : I p → K p → ℝ
  hatArr : I p → K p → ℝ
  hatSrv : I p → K p → ℝ
  arrN : Nat → I p → K p → ℝ -- index n represents system size n+1
  srvN : Nat → I p → K p → ℝ -- index n represents system size n+1
  abdN : Nat → I p → K p → ℝ -- index n represents system size n+1
  alpha : ℝ
  charge : ℝ
  power : ℝ
def avg {p : Parameter} (d : Input p) (f : I p → K p → ℝ) (i : I p) := ∑ k, d.pi k*f i k
def load {p : Parameter} (d : Input p) (i : I p) := avg d d.arr i/avg d d.srv i
def theta {p : Parameter} (d : Input p) (i j : I p) := 2*(∑ k, ∑ l,
  (d.arr i k-load d i*d.srv i k)*(d.arr j l-load d j*d.srv j l)*d.pi k*(d.inverse k l-d.pi l))
def cov {p : Parameter} (d : Input p) (i j : I p) :=
  (if 1 ≤ d.alpha ∧ i=j then 2*avg d d.arr i else 0)+(if d.alpha ≤ 1 then theta d i j else 0)
def coefficients {p : Parameter} (d : Input p) :=
  (∀ k, 0<d.pi k ∧ (∑ l, d.gen k l)=0 ∧ (∑ l, d.pi l*d.gen l k)=0) ∧ (∑ k, d.pi k)=1 ∧
  (∀ k l, (k ≠ l → 0 ≤ d.gen k l) ∧ Relation.ReflTransGen (fun i j => 0<d.gen i j) k l ∧
    (∑ j, (d.pi j-d.gen k j)*d.inverse j l)=(if k=l then 1 else 0) ∧
    (∑ j, d.inverse k j*(d.pi l-d.gen j l))=(if k=l then 1 else 0)) ∧
  (∑ i, load d i)=1 ∧ 0<d.alpha ∧ ∀ i k,
    let b := max (1/2:ℝ) (1-d.alpha/2)
    0<d.arr i k ∧ 0<d.srv i k ∧ 0<d.abd i k ∧
    (∀ n, 0 ≤ d.arrN n i k ∧ 0 < d.srvN n i k ∧ 0 < d.abdN n i k) ∧
    Tendsto (fun n : Nat => d.arrN n i k/((n:ℝ)+1)) atTop (𝓝 (d.arr i k)) ∧
    Tendsto (fun n : Nat => d.srvN n i k) atTop (𝓝 (d.srv i k)) ∧
    Tendsto (fun n : Nat => d.abdN n i k) atTop (𝓝 (d.abd i k)) ∧
    Tendsto (fun n : Nat => ((n:ℝ)+1)^(-b)*(d.arrN n i k-((n:ℝ)+1)*d.arr i k)) atTop (𝓝 (d.hatArr i k)) ∧
    Tendsto (fun n : Nat => ((n:ℝ)+1)^(1-b)*(d.srvN n i k-d.srv i k)) atTop (𝓝 (d.hatSrv i k))
def history {p : Parameter} (d : Input p) (u : Process p) (s : ℝ≥0) : MeasurableSpace p.Outcome :=
  MeasurableSpace.generateFrom {e | d.law e=0} ⊔
    ⨆ (t : ℝ≥0) (_ : t ≤ s), MeasurableSpace.comap (u t) inferInstance ⊔ MeasurableSpace.comap (d.noise t) inferInstance
def independent {p : Parameter} (d : Input p) (u : Process p) :=
  ∀ s t : ℝ≥0, s ≤ t → ∀ e : Set p.Outcome, @MeasurableSet _ (history d u s) e →
    ∀ v : Set (V p), MeasurableSet v →
      let event := {w | (fun i => d.noise t w i-d.noise s w i) ∈ v}
      d.law (e ∩ event)=d.law e*d.law event
def brownian {p : Parameter} (d : Input p) :=
  d.law Set.univ=1 ∧ (∀ e : Set p.Outcome, d.law e=0 → MeasurableSet e) ∧
  (∀ t, Measurable (d.noise t)) ∧ (∀ᵐ w ∂d.law, d.noise 0 w=0 ∧ Continuous (fun t => d.noise t w)) ∧
  (∀ i j, cov d i j=cov d j i) ∧
  (∀ a : V p, 0 ≤ ∑ i, ∑ j, a i*cov d i j*a j) ∧ independent d (fun _ _ _ => 0) ∧
  ∀ s t : ℝ≥0, s ≤ t → ∀ a : V p,
    Measure.map (fun w => ∑ i, a i*(d.noise t w i-d.noise s w i)) d.law =
      gaussianReal 0 (Real.toNNReal (((t:ℝ)-s)*(∑ i, ∑ j, a i*cov d i j*a j)))
def queue {p : Parameter} (x a : V p) (i : I p) := max 0 (∑ j, x j)*a i
def drift {p : Parameter} (d : Input p) (x a : V p) (i : I p) :=
  avg d d.hatArr i-load d i*avg d d.hatSrv i-avg d d.srv i*(x i-queue x a i)-avg d d.abd i*queue x a i
structure Decision (p : Parameter) where
  u : Process p
  x : Process p
def dynamics {p : Parameter} (d : Input p) (a : Decision p) :=
  (∀ t, @Measurable _ _ (history d a.u t) _ (a.x t)) ∧ Measurable (Function.uncurry a.u) ∧
  (∀ t w, (∀ i, 0 ≤ a.u t w i) ∧ (∑ i, a.u t w i)=1) ∧ independent d a.u ∧
  ∀ᵐ w ∂d.law, Continuous (fun t => a.x t w) ∧ ∀ (t : ℝ≥0) (i : I p),
    let b := fun r : ℝ => drift d (a.x r.toNNReal w) (a.u r.toNNReal w) i
    IntegrableOn b (Set.Icc 0 (t:ℝ)) ∧
    a.x t w i=d.initial i+(∫ r in Set.Icc 0 (t:ℝ), b r)+d.noise t w i
def running {p : Parameter} (d : Input p) (a : Decision p) (w : p.Outcome) (t : ℝ) :=
  d.charge*(Real.sqrt (∑ i, (queue (a.x t.toNNReal w) (a.u t.toNNReal w) i)^2))^d.power
def performance {p : Parameter} (d : Input p) (a : Decision p) : ℝ≥0∞ :=
  limsup (fun t : ℝ =>
    (∫⁻ w, ∫⁻ r in Set.Icc 0 t, ENNReal.ofReal (running d a w r) ∂volume ∂d.law)/ENNReal.ofReal t) atTop
def model (p : Parameter) : ModelJudge.Model (Input p) (Process p) ℝ≥0∞ where
  Raw := fun _ => Decision p
  accepts := fun d => 0<p.classes ∧ 0<p.modes ∧ 0<d.charge ∧ 1 ≤ d.power ∧ coefficients d ∧ brownian d
  feasible := dynamics
  observe := fun _ a => a.u
  value := performance
  sense := .min
theorem covarianceSymmetric {p : Parameter} {d : Input p} (h : brownian d) (i j : I p) :
    cov d i j=cov d j i := h.2.2.2.2.1 i j

end
end BrownianQueue
