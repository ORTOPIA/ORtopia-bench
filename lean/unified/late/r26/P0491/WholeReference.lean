import ModelJudge
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.Data.Real.EReal
namespace ArrivalLearning
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal Interval
structure Parameter where
  units : Nat
  components : Nat
structure Input (p : Parameter) where
  discount : ℝ
  cdf : ℝ → ℝ
  density : ℝ → ℝ
  quantile : ℝ → ℝ
  shape : Fin p.components → ℝ
  rate : Fin p.components → ℝ
  weight : Fin p.components → ℝ
  valid : 0 < discount ∧ ∀ i, 0 < shape i ∧ 0 < rate i ∧ 0 ≤ weight i
  sumWeight : ∑ i, weight i = 1
def demand {p} (d : Input p) (x : ℝ) := 1 - d.cdf x
def valuationLaw {p} (d : Input p) : Prop :=
  0 < p.components ∧ Measurable d.quantile ∧
  (∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ d.quantile u) ∧
  (∀ y, 0 ≤ d.cdf y ∧ d.cdf y ≤ 1 ∧
    (y ≤ 0 → d.cdf y = 0) ∧
    volume {u : ℝ | u ∈ Set.Ioo (0:ℝ) 1 ∧ d.quantile u < y} = ENNReal.ofReal (d.cdf y)) ∧
  (∀ x, 0 < x → 0 ≤ d.density x ∧ HasDerivAt d.cdf (d.density x) x ∧
    DifferentiableAt ℝ d.density x) ∧
  (∀ x y, 0 < x → x ≤ y → 0 < demand d y → 0 < demand d x →
    d.density x / demand d x ≤ d.density y / demand d y)
/-- Row i is the quote after i sales and before stockout. All elapsed learning is represented by cumulative acceptance exposure. -/
abbrev Plan (p : Parameter) := Fin p.units → ℝ → ℝ
structure Realization (p : Parameter) where
  price : Plan p
  exposure : Fin p.units → ℝ → ℝ → ℝ
def admissible {p} (d : Input p) (r : Realization p) : Prop := ∀ i,
  Measurable (r.price i) ∧ Measurable (fun a : ℝ × ℝ => r.exposure i a.1 a.2) ∧
  (∀ b t, 0 ≤ b → 0 ≤ t →
    r.exposure i b t = b + ∫ u in (0:ℝ)..t,
      demand d (r.price i (r.exposure i b u))) ∧
  (∀ b t u, 0 ≤ b → 0 ≤ t → 0 ≤ u →
    r.exposure i b (t + u) = r.exposure i (r.exposure i b t) u)
structure State where
  sold : Nat
  elapsed : ℝ
  exposure : ℝ
  lastReceipt : ℝ
def afterArrival {p} (d : Input p) (r : Realization p) (hidden : ℝ)
    (s : State) (mark : ℝ × ℝ) : State :=
  let t := s.elapsed + mark.1/hidden
  if h : s.sold < p.units then
    let i : Fin p.units := ⟨s.sold,h⟩
    let b := r.exposure i s.exposure (mark.1/hidden)
    let quote := r.price i b
    if quote ≤ d.quantile mark.2 then ⟨s.sold+1,t,b,Real.exp (-d.discount*t)*quote⟩
    else ⟨s.sold,t,b,0⟩
  else ⟨s.sold,t,s.exposure,0⟩
/-- Density kernels are normalized on the positive half-line. The same hidden rate persists across all arrivals. -/
def gammaKernel (a b x : ℝ) : ℝ := if 0 < x then x^(a-1)*Real.exp (-b*x) else 0
def prior {p} (d : Input p) (x : ℝ) : ℝ≥0∞ :=
  ∑ i, ENNReal.ofReal (d.weight i * gammaKernel (d.shape i) (d.rate i) x /
    (∫ y : ℝ, gammaKernel (d.shape i) (d.rate i) y))
def markDensity {p} (d : Input p) (z : ℝ × ℝ) : ℝ≥0∞ :=
  if 0 ≤ z.1 ∧ 0 < z.2 ∧ z.2 < 1 then ENNReal.ofReal (Real.exp (-z.1)) else 0
def likelihood {p} (d : Input p) (sold : Nat) (b : ℝ) (i : Fin p.components) : ℝ :=
  d.weight i * (∫ y : ℝ, gammaKernel (d.shape i + sold) (d.rate i + b) y) /
    (∫ y : ℝ, gammaKernel (d.shape i) (d.rate i) y)
def posterior {p} (d : Input p) (sold : Nat) (b : ℝ) (i : Fin p.components) :=
  (d.shape i + sold, d.rate i + b, likelihood d sold b i / ∑ j, likelihood d sold b j)
def expectedPart {p} (d : Input p) (r : Realization p) (sign : ℝ) : ℝ≥0∞ :=
  ∫⁻ hidden : ℝ, prior d hidden * ∑' n : Nat,
    ∫⁻ marks : Fin (n+1) → ℝ × ℝ,
      (∏ j, markDensity d (marks j)) * ENNReal.ofReal (sign *
        ((List.ofFn marks).foldl (afterArrival d r hidden) ⟨0,0,0,0⟩).lastReceipt)
abbrev PublishedPolicy (p : Parameter) := Fin p.units → Set.Ici (0 : ℝ) → ℝ
def model (p : Parameter) : ModelJudge.Model (Input p) (PublishedPolicy p) EReal where
  Raw := fun _ => Realization p
  accepts := valuationLaw
  feasible := admissible
  observe := fun _ r i exposure => r.price i exposure.val
  value := fun d r => (expectedPart d r 1 : EReal) - (expectedPart d r (-1) : EReal)
  sense := .max
end
end ArrivalLearning


namespace WholeReference
abbrev Parameter := ArrivalLearning.Parameter
abbrev Input := ArrivalLearning.Input
abbrev Plan := ArrivalLearning.PublishedPolicy
abbrev Value (_ : Parameter) := EReal
noncomputable def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) := ArrivalLearning.model p
end WholeReference
