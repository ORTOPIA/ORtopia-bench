import ModelJudge
import Mathlib.Probability.Distributions.Gaussian
import Mathlib.Data.Real.Archimedean

namespace UniformStock
open scoped BigOperators
noncomputable section
set_option autoImplicit false

open MeasureTheory
inductive Task | finite | repeating | common deriving DecidableEq
structure Input where
  task : Task
  periods : Nat
  opening : ℝ
  demandAtOne : ℝ
  slope : ℝ
  halfWidth : ℝ
  fixedCost : ℝ
  purchaseCost : ℝ
  closingBase : ℝ
  closingRate : ℝ
structure Order where
  target : ℝ
  price : ℝ
structure Record where
  issued : Order
  demand : ℝ
abbrev Rule := List Record → ℝ → Order
structure Cycle where
  threshold : ℝ
  level : ℝ
  price : ℝ → ℝ
inductive Plan | adaptive (rule : Rule) | fixedCycle (s : Cycle)
def mean (d : Input) (p : ℝ) := d.demandAtOne+d.slope*(1-p)
def avg (d : Input) (f : ℝ → ℝ) := (∫ e in Set.Icc (-d.halfWidth) d.halfWidth, f e)/(2*d.halfWidth)
def realCost (d : Input) (x : ℝ) := d.closingBase+d.closingRate*|x|
def profit (d : Input) (x : ℝ) (a : Order) (dem : ℝ) :=
  a.price*dem-d.purchaseCost*(a.target-x)-(if x<a.target then d.fixedCost else 0)-realCost d (a.target-dem)
def expected (d : Input) (rule : Rule) : Nat → List Record → ℝ → ℝ
  | 0,_,_ => 0
  | n+1,h,x => let a := rule h x
               avg d fun e => let dem := mean d a.price+e
                              profit d x a dem + expected d rule n (h++[⟨a,dem⟩]) (a.target-dem)
def implementable (d : Input) (rule : Rule) : Nat → List Record → ℝ → Prop
  | 0,_,_ => True
  | n+1,h,x =>
    let a := rule h x
    x ≤ a.target ∧ 0 ≤ a.price ∧ a.price ≤ 1 ∧
    IntegrableOn (fun e => let dem := mean d a.price+e
                          profit d x a dem + expected d rule n (h++[⟨a,dem⟩]) (a.target-dem))
      (Set.Icc (-d.halfWidth) d.halfWidth) ∧
    ∀ e ∈ Set.Icc (-d.halfWidth) d.halfWidth,
      let dem := mean d a.price+e
      implementable d rule n (h++[⟨a,dem⟩]) (a.target-dem)
def common : Rule := fun h x => ⟨max x (match h.getLast? with | none => 1 | some r => r.demand),1⟩
def stationary (s : Cycle) : Rule := fun _ x => ⟨if x<s.threshold then s.level else x,s.price x⟩
def lengthBound (d : Input) (s : Cycle) := ⌈(s.level-s.threshold)/(d.demandAtOne-d.halfWidth)⌉₊+1
def cycleSum (d : Input) (s : Cycle) (counting : Bool) : Nat → ℝ → ℝ
  | 0,_ => 0
  | n+1,x => if x<s.threshold then 0 else
      let p := s.price x
      avg d fun e => let next := x-mean d p-e
                     (if counting then 1 else (p-d.purchaseCost)*mean d p-realCost d next) + cycleSum d s counting n next
def rate (d : Input) (s : Cycle) :=
  (cycleSum d s false (lengthBound d s) s.level-d.fixedCost)/cycleSum d s true (lengthBound d s) s.level
def total (d : Input) (a : Rule) := expected d a d.periods [] d.opening
def benchmark (d : Input) := sSup {v : ℝ | ∃ a, implementable d a d.periods [] d.opening ∧ v=total d a}
def model : ModelJudge.Model Input Plan (ℝ × ℝ) where
  Raw := fun _ => Plan
  accepts := fun d => 0<d.periods ∧ 0<d.halfWidth ∧ 0≤d.slope ∧ d.halfWidth<d.demandAtOne ∧
    0≤d.fixedCost ∧ 0≤d.purchaseCost ∧ 0≤d.closingRate
  feasible := fun d (a : Plan) => match d.task,a with
    | .finite,.adaptive r => implementable d r d.periods [] d.opening
    | .common,.adaptive r => r=common ∧ implementable d r d.periods [] d.opening
    | .repeating,.fixedCycle s => s.threshold ≤ s.level ∧ Measurable s.price ∧
        (∀ x, 0 ≤ s.price x ∧ s.price x ≤ 1) ∧ implementable d (stationary s) d.periods [] d.opening
    | _,_ => False
  observe := fun _ a => a
  value := fun d (a : Plan) => match a with
    | .adaptive r => (total d r/d.periods,benchmark d-total d r)
    | .fixedCycle s => (rate d s,total d (stationary s)/d.periods)
  sense := .max
theorem firstCommonOrder (x : ℝ) : (common [] x).target = max x 1 := rfl

end
end UniformStock
