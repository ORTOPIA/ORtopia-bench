import ModelJudge
import Mathlib.Data.Real.EReal
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology
noncomputable section
structure Parameter where
  milestones : Nat
abbrev Path := Nat → ℝ × ℝ -- interarrival time and private willingness to pay
abbrev Mark (p : Parameter) := Fin p.milestones
structure Input (p : Parameter) where
  horizon : ℝ
  capacity : ℝ
  rate : ℝ
  upper : ℝ
  cdf : ℝ → ℝ
  inverseSurvival : ℝ → ℝ
  star : ℝ
  sigma : ℝ
  lowerDensity : ℝ
  upperDensity : ℝ
  slope : ℝ
  deadline : Mark p → ℝ
  salesTarget : Mark p → Option ℝ
  cashTarget : Mark p → Option ℝ
  salesPenalty : Mark p → ℝ
  cashPenalty : Mark p → ℝ
  law : Measure Path
abbrev Sale := ℝ × ℝ -- epoch and price actually paid
abbrev Event := ℝ × ℝ × Bool -- time, publicly posted price, sold
abbrev Policy := ℝ → List Event → ℝ
structure Feedback where
  post : Policy
  quote : Policy
abbrev Plan (_ : Parameter) := Policy
abbrev Value (_ : Parameter) := EReal
variable {p : Parameter}
def survival (d : Input p) (v : ℝ) := 1-d.cdf v
def arrival (w : Path) (k : Nat) := ∑ j ∈ Finset.range (k+1), (w j).1
def waitCDF (rate t : ℝ) := if t<0 then 0 else 1-Real.exp (-rate*t)
def revenueRate (d : Input p) (r : ℝ) := r*d.inverseSurvival (r/d.rate)
def target (v : Option ℝ) := v.getD 0
def salesThrough (s : List Sale) (t : ℝ) := (s.filter (fun v => decide (v.1≤t))).length
def revenueThrough (s : List Sale) (t : ℝ) :=
  ((s.filter (fun v => decide (v.1≤t))).map Prod.snd).foldl (·+·) 0
def visits (d : Input p) (w : Path) : Nat := by
  classical exact if h : ∃ k, d.horizon < arrival w k then Nat.find h else 0
def purchases (h : List Event) : List Sale :=
  (h.filter (fun e => e.2.2)).map (fun e => (e.1,e.2.1))
def visit (capacity : ℝ) (quote : Policy) (t willingness : ℝ) (past : List Event) : List Event :=
  let price := quote t past
  let sold := decide (((purchases past).length+1 : Nat) ≤ capacity ∧ price ≤ willingness)
  past ++ [(t,price,sold)]
def history (d : Input p) (x : Feedback) (w : Path) : List Event :=
  (List.range (visits d w)).foldl (fun past k => visit d.capacity x.quote (arrival w k) (w k).2 past) []
def sales (d : Input p) (x : Feedback) (w : Path) := purchases (history d x w)
def profit (d : Input p) (x : Feedback) (w : Path) : ℝ :=
  let s := sales d x w
  revenueThrough s d.horizon - ∑ i, (d.salesPenalty i *
    max (target (d.salesTarget i) - salesThrough s (d.deadline i)) 0 +
    d.cashPenalty i * max (target (d.cashTarget i) - revenueThrough s (d.deadline i)) 0)
def pathPrice (d : Input p) (x : Feedback) (w : Path) (t : ℝ) :=
  x.post t ((history d x w).filter (fun v => decide (v.1≤t)))
def processLaw (d : Input p) : Prop :=
  d.law univ = 1 ∧
  (∀ (S : Finset Nat) (a b : Nat → ℝ),
   d.law {w | ∀ k ∈ S, (w k).1 ≤ a k ∧ (w k).2 ≤ b k} =
       ∏ k ∈ S, ENNReal.ofReal (waitCDF d.rate (a k)*d.cdf (b k))) ∧
  ∀ᵐ w ∂d.law, (∀ k, 0 < (w k).1) ∧ ∃ k, d.horizon < arrival w k
def legal (d : Input p) : Prop :=
  let D := Icc 0 d.upper
  let bestRate := d.rate * survival d d.star
  0<d.horizon ∧ 0≤d.capacity ∧ 0<d.rate ∧ 0<d.upper ∧ processLaw d ∧
  (∀ y, 0≤d.cdf y ∧ d.cdf y≤1 ∧ (y<0 → d.cdf y=0) ∧ (d.upper≤y → d.cdf y=1)) ∧
  Monotone d.cdf ∧ ContDiffOn ℝ 1 (survival d) D ∧
  (∀ a ∈ Icc (0:ℝ) 1, d.inverseSurvival a ∈ D ∧ survival d (d.inverseSurvival a)=a) ∧
  (∀ v ∈ D, d.inverseSurvival (survival d v)=v) ∧
  StrictConcaveOn ℝ (Icc 0 d.rate) (revenueRate d) ∧
  d.star ∈ D ∧ (∀ v ∈ D, v*survival d v≤d.star*survival d d.star) ∧
  0<d.sigma ∧ d.capacity/d.horizon≤bestRate-d.sigma ∧
  0<d.lowerDensity ∧ 0<d.upperDensity ∧ 0<d.slope ∧
  (∀ v ∈ Icc d.star d.upper, d.lowerDensity≤derivWithin d.cdf D v ∧
    derivWithin d.cdf D v≤d.upperDensity) ∧
  d.slope≤deriv (revenueRate d) (bestRate-d.sigma/2) ∧
  StrictMono d.deadline ∧ (∃ i, d.deadline i=d.horizon) ∧
  (∀ i, 0<d.deadline i ∧ d.deadline i≤d.horizon ∧ 0<d.salesPenalty i ∧
    0<d.cashPenalty i ∧ (d.deadline i=d.horizon ∨ (d.salesTarget i).isSome ∨ (d.cashTarget i).isSome) ∧
    0≤target (d.salesTarget i) ∧ target (d.salesTarget i)≤d.capacity ∧ 0≤target (d.cashTarget i) ∧
    target (d.salesTarget i)/d.deadline i≤bestRate-d.sigma ∧
    target (d.cashTarget i)/d.deadline i≤d.star*bestRate-d.sigma) ∧
  ∀ i j, i<j →
    (∀ a b, d.salesTarget i=some a → d.salesTarget j=some b → a≤b) ∧
    (∀ a b, d.cashTarget i=some a → d.cashTarget j=some b → a≤b)
def admissible (d : Input p) (x : Feedback) : Prop :=
  x.quote 0 [] = x.post 0 [] ∧ AEStronglyMeasurable (profit d x) d.law ∧
  (∀ n, Measurable (fun z : ℝ × (Fin n → Event) => x.post z.1 (List.ofFn z.2)) ∧
     Measurable (fun z : ℝ × (Fin n → Event) => x.quote z.1 (List.ofFn z.2))) ∧
  ∀ᵐ w ∂d.law, ((sales d x w).length : ℝ) ≤ d.capacity ∧
    (∀ t ∈ Ico 0 d.horizon, ContinuousWithinAt (pathPrice d x w) (Ici t) t) ∧
    ∀ t ∈ Ioc 0 d.horizon, Tendsto (pathPrice d x w) (𝓝[<] t)
      (𝓝 (x.quote t ((history d x w).filter (fun e => decide (e.1 < t)))))
def payoff (d : Input p) (x : Feedback) : EReal :=
  ((∫⁻ w, ENNReal.ofReal (profit d x w) ∂d.law) : EReal) -
  ((∫⁻ w, ENNReal.ofReal (-profit d x w) ∂d.law) : EReal)
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Feedback
  accepts := legal
  feasible := admissible
  observe := fun _ x => x.post
  value := payoff
  sense := .max
end
end WholeReference
