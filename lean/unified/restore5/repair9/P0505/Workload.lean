import FiniteReference
import Mathlib.Probability.Process.Adapted
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.LiminfLimsup

/-!
P0505. Additional comparison interface. A positive scale is stored as k+1.
The finite problem uses FiniteReference without changing its choices or its cost.
The diffusion is a separate weak-control problem, with its own sample space.
No value, optimality certificate, or limiting equality is imported.
-/
namespace Workload505
noncomputable section
set_option autoImplicit false
open FiniteReference MeasureTheory Filter
open scoped BigOperators ENNReal NNReal Topology Classical

abbrev Mix (p : Parameter) := Fin p.nClass → Fin p.nServer → ℝ
variable {p : Parameter}

/-- The same family supplies every finite input and both orders of its rate data. -/
structure Family (p : Parameter) where
  queue : ℕ → Input p
  gamma : ℝ
  h : Fin p.nClass → ℝ
  arrival : Fin p.nClass → ℝ
  arrivalHat : Fin p.nClass → ℝ
  ca2 : Fin p.nClass → ℝ
  mu : Mix p
  muHat : Mix p
  cs2 : Mix p
  lowEnd : Mix p
  highEnd : Mix p

def alpha (d : Family p) (i : Fin p.nClass) : ℝ := ∑ k, d.mu i k

def inSegment (d : Family p) (x : Mix p) : Prop :=
  ∃ r : ℝ, r ∈ Set.Icc (0:ℝ) 1 ∧
    ∀ i k, x i k = (1-r) * d.lowEnd i k + r * d.highEnd i k

def full (d : Family p) (x : Mix p) : Prop :=
  (∀ i k, 0 ≤ x i k) ∧ (∀ i, (∑ k, d.mu i k * x i k) = d.arrival i) ∧
  ∀ k, (∑ i, x i k) = 1

def drift (d : Family p) (x : Mix p) : ℝ :=
  ∑ i, (d.arrivalHat i - ∑ k, d.muHat i k * x i k) / alpha d i

def variance (d : Family p) (x : Mix p) : ℝ :=
  ∑ i, (d.arrival i * d.ca2 i + ∑ k, d.mu i k * d.cs2 i k * x i k) / (alpha d i)^2

def compatible (d : Family p) : Prop :=
  (∀ n, (model p).accepts (d.queue n) ∧ (d.queue n).scale = n+1 ∧
    (d.queue n).discount = d.gamma ∧ (d.queue n).holding = d.h) ∧
  (∀ i, 0 < d.arrival i ∧ 0 < d.ca2 i ∧ ∀ k,
    0 < d.mu i k ∧ 0 < d.cs2 i k ∧ d.arrival i ≠ d.mu i k) ∧
  d.lowEnd ≠ d.highEnd ∧ (∀ x, inSegment d x ↔ full d x) ∧
  (∀ x, inSegment d x → 0 < variance d x) ∧
  (∀ i j k, d.mu i k / alpha d i = d.mu j k / alpha d j) ∧
  (∑ i, d.arrival i / alpha d i) = 1

def eligible (d : Family p) (n : ℕ) (x : Plan p) : Prop :=
  (model p).accepts (d.queue n) ∧ (model p).feasible (d.queue n) x

def scaledCost (d : Family p) (n : ℕ) (x : Plan p) : ℝ :=
  (model p).value (d.queue n) x

/-- f43, via a greatest lower bound. No optimizer of the finite queue is required. -/
def finiteValue (d : Family p) (n : ℕ) (v : ℝ) : Prop :=
  IsGLB {a : ℝ | ∃ x : Plan p, eligible d n x ∧ a = scaledCost d n x} v

abbrev Clock := ℝ≥0
abbrev Process (W A : Type) := Clock → W → A

/-- The filtration belongs to this basis, never to the discrete queue input. -/
structure Basis where
  W : Type
  events : MeasurableSpace W
  law : @Measure W events
  probability : @IsProbabilityMeasure W events law
  info : Filtration Clock events
  B : Process W ℝ

/-- External stochastic primitives are deliberately separated from the optimization.
The standard Brownian predicate includes independence of increments from the
past filtration. The integral is with respect to the supplied B, from 0 to t. -/
structure StochasticOps where
  standardBrownian : Basis → Prop
  ito : (w : Basis) → Process w.W ℝ → Process w.W ℝ

structure Control (p : Parameter) (w : Basis) where
  xi : Process w.W (Mix p)
  z : Process w.W ℝ
  regulator : Process w.W ℝ

/-- For continuous nonnegative Z and continuous nondecreasing L, zero
Stieltjes contact integral is equivalent to L being constant on every
closed interval on which Z is strictly positive. -/
def reflects (Z L : Clock → ℝ) : Prop :=
  Continuous Z ∧ Continuous L ∧ (∀ t, 0 ≤ Z t) ∧ L 0 = 0 ∧ Monotone L ∧
  ∀ a b : Clock, a ≤ b → (∀ t ∈ Set.Icc a b, 0 < Z t) → L a = L b

def wAdmissible (o : StochasticOps) (d : Family p) (start : ℝ)
    (w : Basis) (u : Control p w) : Prop :=
  letI : MeasurableSpace w.W := w.events
  0 ≤ start ∧ o.standardBrownian w ∧ Adapted w.info w.B ∧
  ProgMeasurable w.info u.xi ∧ Adapted w.info u.z ∧ Adapted w.info u.regulator ∧
  ∀ᵐ ω ∂w.law,
    (∀ᵐ s : ℝ ∂volume.restrict (Set.Ici 0), inSegment d (u.xi s.toNNReal ω)) ∧
    reflects (fun t => u.z t ω) (fun t => u.regulator t ω) ∧
    u.z 0 ω = start ∧
    ∀ t : Clock, u.z t ω = start +
      (∫ s in Set.Icc (0:ℝ) (t:ℝ), drift d (u.xi s.toNNReal ω)) +
      o.ito w (fun s a => Real.sqrt (variance d (u.xi s a))) t ω + u.regulator t ω

def wCost (d : Family p) (w : Basis) (u : Control p w) : ℝ≥0∞ :=
  letI : MeasurableSpace w.W := w.events
  ∫⁻ ω, ∫⁻ t in Set.Ici (0:ℝ),
    ENNReal.ofReal (Real.exp (-d.gamma * t) * u.z t.toNNReal ω) ∂volume ∂w.law

/-- f56. Take the infimum across admissible bases as well as controls. -/
def wValue (o : StochasticOps) (d : Family p) (start : ℝ) : ℝ≥0∞ :=
  sInf {a | ∃ (w : Basis) (u : Control p w), wAdmissible o d start w u ∧ a = wCost d w u}


/-- f31: choose the larger h*α, resolving ties by the smaller zero-based index. -/
def priorityPair (d : Family p) (i q : Fin p.nClass) : Prop :=
  i ≠ q ∧ (d.h q * alpha d q < d.h i * alpha d i ∨
    (d.h q * alpha d q = d.h i * alpha d i ∧ i.val < q.val))

/-- Non-preemptive policy rules and event traces are separate, externally
supplied predicates on finite allocations, not a cost or convergence oracle. -/
structure PolicyRules (p : Parameter) where
  nonPreemptive : Input p → Plan p → Prop
  followsModeAtEpochs : Family p → ℕ → ℕ → Plan p → Prop

/-- f24, f64: for system n+1 the batch exponent is 9/20. -/
def threshold (n : ℕ) : ℕ := ⌈((n:ℝ) + 1) ^ ((9:ℝ)/20)⌉₊

def allowedSequence (d : Family p) (rules : PolicyRules p) (x : ℕ → Plan p) : Prop :=
  ∀ n, eligible d n (x n) ∧ rules.nonPreemptive (d.queue n) (x n) ∧
    rules.followsModeAtEpochs d n (threshold n) (x n)

/-- Extended nonnegative costs permit an unbounded competing limsup.
The original real-valued costs must be nonnegative before this embedding. -/
def upperCost (d : Family p) (x : ℕ → Plan p) : ℝ≥0∞ :=
  Filter.limsup (fun n => ENNReal.ofReal (scaledCost d n (x n))) atTop

def finiteReport (d : Family p) (rules : PolicyRules p) (n : ℕ)
    (x : Plan p) (lo hi : ℝ) : Prop :=
  eligible d n x ∧ rules.nonPreemptive (d.queue n) x ∧
    lo ≤ scaledCost d n x ∧ scaledCost d n x ≤ hi

/-- f43, f59, f60, f64. This is an obligation to prove, never an assumption
on input. The chosen policies attain the limit, while individual finite infima
need not be attained. A separate finite-grid approximation is not used here.
The renewal-law coupling, moment hypotheses, concrete dispatch trace
semantics, and stochastic integration laws remain external to this interface. -/
def limitClaim (o : StochasticOps) (d : Family p) (r : PolicyRules p)
    (x : ℕ → Plan p) (v : ℝ) : Prop :=
  compatible d ∧ (∀ n y, eligible d n y → 0 ≤ scaledCost d n y) ∧
  0 ≤ v ∧ allowedSequence d r x ∧
  (∃ vals : ℕ → ℝ, (∀ n, finiteValue d n (vals n)) ∧ Tendsto vals atTop (𝓝 v)) ∧
  Tendsto (fun n => scaledCost d n (x n)) atTop (𝓝 v) ∧
  upperCost d x = ENNReal.ofReal v ∧
  IsLeast {a : ℝ≥0∞ | ∃ y, allowedSequence d r y ∧ a = upperCost d y} (ENNReal.ofReal v) ∧
  ∃ i q, priorityPair d i q ∧
    ENNReal.ofReal v = ENNReal.ofReal (d.h q * alpha d q) * wValue o d 0

end
end Workload505
