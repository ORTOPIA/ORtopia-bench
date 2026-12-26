import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.MeasureTheory.Constructions.Prod.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import PlanGraph
import GraphTransfer
import Submission
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
-- import Mathlib.MeasureTheory.Constructions.Prod.Integral
-- import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
-- import Mathlib.MeasureTheory.Function.LocallyIntegrable
namespace Feeder
variable {p : GParam}
abbrev linePair (d : GInput p) (f : ℝ → ℝ → ℝ) :=
  d.integral 0 d.lengthRoad (fun u => d.integral 0 d.widthRoad (f u))
structure Laws (d : GInput p) : Prop where
  finite : ∀ f, d.continuousArea d.lengthRoad d.widthRoad f →
    d.finiteArea d.lengthRoad d.widthRoad f
  add : ∀ f g, d.continuousArea d.lengthRoad d.widthRoad f →
    d.continuousArea d.lengthRoad d.widthRoad g →
    d.continuousArea d.lengthRoad d.widthRoad (fun u v => f u v + g u v)
  scale : ∀ (c : ℝ) f, d.continuousArea d.lengthRoad d.widthRoad f →
    d.continuousArea d.lengthRoad d.widthRoad (fun u v => c * f u v)
  sum : ∀ f g, d.continuousArea d.lengthRoad d.widthRoad f →
    d.continuousArea d.lengthRoad d.widthRoad g →
    d.areaIntegral d.lengthRoad d.widthRoad (fun u v => f u v + g u v) =
      linePair d f + linePair d g
  hom : ∀ (c : ℝ) f, d.continuousArea d.lengthRoad d.widthRoad f →
    d.areaIntegral d.lengthRoad d.widthRoad (fun u v => c * f u v) =
      c * d.areaIntegral d.lengthRoad d.widthRoad f

open MeasureTheory
open scoped Set

abbrev axis (l : ℝ) : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc 0 l)
abbrev box (l w : ℝ) : Set (ℝ × ℝ) := (Set.Icc 0 l) ×ˢ (Set.Icc 0 w)
abbrev surface (f : ℝ → ℝ → ℝ) (x : ℝ × ℝ) := f x.1 x.2

/-- Area is the product measure, independently of any iterated formula. -/
def realize (d : GInput p) : GInput p :=
  {d with
    continuousArea := fun l w f => ContinuousOn (surface f) (box l w)
    integral := fun a b f => ∫ x in Set.Icc a b, f x
    areaIntegral := fun l w f => ∫ x, surface f x ∂(axis l).prod (axis w)
    finiteLine := fun l f => Integrable f (axis l)
    finiteArea := fun l w f => Integrable (surface f) ((axis l).prod (axis w))}

theorem onBox (l w : ℝ) (f : ℝ → ℝ → ℝ)
    (h : ContinuousOn (surface f) (box l w)) :
    Integrable (surface f) ((axis l).prod (axis w)) := by
  unfold axis
  rw [Measure.prod_restrict]
  exact h.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

theorem productRules (d : GInput p) : Laws (realize d) := by
  let l := d.lengthRoad
  let w := d.widthRoad
  constructor
  · intro f hf
    exact onBox l w f hf
  · intro f g hf hg
    change ContinuousOn (surface f) (box l w) at hf
    change ContinuousOn (surface g) (box l w) at hg
    exact hf.add hg
  · intro c f hf
    change ContinuousOn (surface f) (box l w) at hf
    exact (show ContinuousOn (fun _ : ℝ × ℝ => c) (box l w) from continuousOn_const).mul hf
  · intro f g hf hg
    have a := onBox l w f hf
    have b := onBox l w g hg
    exact (integral_add a b).trans
      (congrArg₂ (· + ·) (integral_prod (surface f) a) (integral_prod (surface g) b))
  · intro c f _
    exact integral_mul_left (μ := (axis l).prod (axis w)) c (surface f)

theorem half (a b c e : ℝ) : a / 2 * b * c * e = a * b * c * e / 2 := by ring
theorem ride (a b s u v f g q z : ℝ) :
    a * s * u * f * q + b * s * v * g * z =
    s * (a * u * f * q + b * v * g * z) := by ring


/-- Equations (15c)-(15f), positivity and integrability of the four decisions.
    The following two predicates factor the exact public reference. -/
def physical (d : GInput p) (x : GPlan p) : Prop :=
    ((d.finiteLine d.lengthRoad x.spacing) ∧ (d.finiteLine d.lengthRoad x.headP) ∧ (d.finiteLine d.lengthRoad x.headD) ∧ (d.finiteArea d.lengthRoad d.widthRoad x.stopGap)) ∧
    (∀ v0 : ℝ, (((0 ≤ v0) ∧ (v0 ≤ d.lengthRoad)) → (((x.spacing v0) > 0) ∧ ((x.headP v0) > 0) ∧ ((x.headD v0) > 0) ∧ (∀ v1 : ℝ, (((0 ≤ v1) ∧ (v1 ≤ d.widthRoad)) → ((x.stopGap v0 v1) > 0)))))) ∧
    (∀ v0 : ℝ, (((0 ≤ v0) ∧ (v0 ≤ d.lengthRoad)) → (((((d.integral 0 d.widthRoad (fun v1 : ℝ => (d.pickup v0 v1))) * (x.spacing v0)) * (x.headP v0)) ≤ d.capacity) ∧ ((((d.integral 0 d.widthRoad (fun v1 : ℝ => (d.dropoff v0 v1))) * (x.spacing v0)) * (x.headD v0)) ≤ d.capacity)))) ∧
    (∀ v0 : ℝ, (((0 ≤ v0) ∧ (v0 ≤ d.lengthRoad)) → ((d.minHead ≤ (x.headP v0)) ∧ ((x.headP v0) ≤ d.maxHead) ∧ ((max d.minHead d.trunk) ≤ (x.headD v0)) ∧ ((x.headD v0) ≤ d.maxHead))))

def finiteCharges (d : GInput p) (x : GPlan p) : Prop :=
    (d.finiteArea d.lengthRoad d.widthRoad (fun v0 : ℝ => (fun v1 : ℝ => (1 / ((x.spacing v0) * (x.stopGap v0 v1)))))) ∧
    (d.finiteArea d.lengthRoad d.widthRoad (fun v0 : ℝ => (fun v1 : ℝ => ((d.fixedLoss / ((x.spacing v0) * (x.stopGap v0 v1))) * ((1 / (x.headP v0)) + (1 / (x.headD v0))))))) ∧
    (d.finiteArea d.lengthRoad d.widthRoad (fun v0 : ℝ => (fun v1 : ℝ => ((d.alight + d.board) * ((d.pickup v0 v1) + (d.dropoff v0 v1)))))) ∧
    (d.finiteArea d.lengthRoad d.widthRoad (fun v0 : ℝ => (fun v1 : ℝ => ((((x.spacing v0) + (x.stopGap v0 v1)) / (4 * d.walkSpeed)) * ((d.pickup v0 v1) + (d.dropoff v0 v1)))))) ∧
    (d.finiteArea d.lengthRoad d.widthRoad (fun v0 : ℝ => (fun v1 : ℝ => ((((((x.headP v0) / 2) + ((((d.alight / 2) * (x.spacing v0)) * (x.headP v0)) * (d.integral 0 d.widthRoad (fun v2 : ℝ => (d.pickup v0 v2))))) + d.toTrunk) + (d.trunk / 2)) * (d.pickup v0 v1))))) ∧
    (d.finiteArea d.lengthRoad d.widthRoad (fun v0 : ℝ => (fun v1 : ℝ => (((d.toFeeder + ((x.headD v0) / 2)) + ((((d.board / 2) * (x.spacing v0)) * d.trunk) * (d.integral 0 d.widthRoad (fun v2 : ℝ => (d.dropoff v0 v2))))) * (d.dropoff v0 v1))))) ∧
    (d.finiteArea d.lengthRoad d.widthRoad (fun v0 : ℝ => (fun v1 : ℝ => (((v0 + v1) / d.busSpeed) * ((d.pickup v0 v1) + (d.dropoff v0 v1)))))) ∧
    (d.finiteArea d.lengthRoad d.widthRoad (fun v0 : ℝ => (fun v1 : ℝ => (((d.integral v1 d.widthRoad (fun v2 : ℝ => (d.pickup v0 v2))) + (d.integral v1 d.widthRoad (fun v2 : ℝ => (d.dropoff v0 v2)))) / (x.stopGap v0 v1))))) ∧
    (d.finiteArea d.lengthRoad d.widthRoad (fun v0 : ℝ => (fun v1 : ℝ => (((((d.board * (x.spacing v0)) * (x.headP v0)) * (d.pickup v0 v1)) * (d.integral v1 d.widthRoad (fun v2 : ℝ => (d.pickup v0 v2)))) + ((((d.alight * (x.spacing v0)) * (x.headD v0)) * (d.dropoff v0 v1)) * (d.integral v1 d.widthRoad (fun v2 : ℝ => (d.dropoff v0 v2)))))))) ∧
    (d.finiteLine d.lengthRoad (fun v0 : ℝ => (((d.widthRoad + v0) / (x.spacing v0)) * ((1 / (x.headP v0)) + (1 / (x.headD v0)))))) ∧
    (d.finiteLine d.lengthRoad (fun v0 : ℝ => (((d.widthRoad + v0) / ((x.spacing v0) * d.busSpeed)) * ((1 / (x.headP v0)) + (1 / (x.headD v0))))))


theorem publicScope (d : GInput p) (x : GPlan p) :
    (gold p).feasible d x ↔ physical d x ∧ finiteCharges d x := by
  simp only [gold,WholeReference.model,physical,finiteCharges,and_assoc]

theorem physicalIff (d : GInput p) (x : GPlan p) :
    physical d x ↔ (submitted p).feasible d x := by
  simp only [physical,submitted,max_le_iff,and_assoc]
  constructor
  · rintro ⟨s,u,v,b,pos,cap,head⟩
    refine ⟨?_,fun i hi => (pos i hi).2.2.2,s,u,v,b,cap,head⟩
    intro i hi
    exact ⟨(pos i hi).1,(pos i hi).2.1,(pos i hi).2.2.1⟩
  · rintro ⟨pos,gap,s,u,v,b,cap,head⟩
    refine ⟨s,u,v,b,?_,cap,head⟩
    intro i hi
    exact ⟨(pos i hi).1,(pos i hi).2.1,(pos i hi).2.2,gap i hi⟩

/-- The submitted data definition leaves K unrestricted. Capacity constraints
    still use its actual value, including for negative and zero capacities. -/
def valid (d : GInput p) : Prop :=
    ((d.lengthRoad > 0) ∧ (d.widthRoad > 0) ∧ (d.trunk > 0) ∧ (d.walkSpeed > 0) ∧ (d.busSpeed > 0) ∧ (d.timeValue > 0) ∧ (d.fixedLoss ≥ 0) ∧ (d.alight ≥ 0) ∧ (d.board ≥ 0) ∧ (d.toTrunk ≥ 0) ∧ (d.toFeeder ≥ 0) ∧ (d.stopRate ≥ 0) ∧ (d.distanceRate ≥ 0) ∧ (d.fleetRate ≥ 0)) ∧
    ((d.continuousArea d.lengthRoad d.widthRoad d.pickup) ∧ (d.continuousArea d.lengthRoad d.widthRoad d.dropoff)) ∧
    (∀ v0 : ℝ, (∀ v1 : ℝ, ((((0 ≤ v0) ∧ (v0 ≤ d.lengthRoad)) ∧ ((0 ≤ v1) ∧ (v1 ≤ d.widthRoad))) → (((d.pickup v0 v1) ≥ 0) ∧ ((d.dropoff v0 v1) ≥ 0)))))

theorem inputs (d : GInput p) :
    (gold p).accepts d ↔ valid d ∧ d.capacity ≥ 0 := by
  simp only [gold,WholeReference.model,valid]
  constructor
  · rintro ⟨⟨l,w,k,rest⟩,a⟩
    exact ⟨⟨⟨l,w,rest⟩,a⟩,k⟩
  · rintro ⟨⟨⟨l,w,rest⟩,a⟩,k⟩
    exact ⟨⟨l,w,k,rest⟩,a⟩

/-- Cost expressions are evaluated twice: first as the actual public real
    expressions (checked by definitional equality below), then in the
    nonnegative extended reals with a separate undefined value. -/
structure Eval (V : Type) where
  plus : V → V → V
  scale : ℝ → V → V
  labor : ℝ → V → ℝ → V
  line : (ℝ → ℝ) → V
  area : (ℝ → ℝ → ℝ) → V
  demand : (ℝ → ℝ → ℝ) → V

def ordinary (d : GInput p) : Eval ℝ where
  plus := (· + ·)
  scale := (· * ·)
  labor := fun c v t => c * v / t
  line := d.integral 0 d.lengthRoad
  area := d.areaIntegral d.lengthRoad d.widthRoad
  demand := linePair d

def evaluate {V : Type} (d : GInput p) (x : GPlan p) (E : Eval V) (split : Bool) : V :=
  let S := x.spacing
  let B := x.stopGap
  let U := fun i => 1 / x.headP i + 1 / x.headD i
  let F := fun (f : ℝ → ℝ → ℝ) (i j : ℝ) => d.integral j d.widthRoad (f i)
  let D := fun i j => d.pickup i j + d.dropoff i j
  let stop := E.scale (d.stopRate / d.timeValue) (E.area fun i j => 1 / (S i * B i j))
  let mile := E.scale (d.distanceRate / d.timeValue)
    (E.line fun i => (d.widthRoad + i) / S i * U i)
  let cruise := E.line fun i => (d.widthRoad + i) / (S i * d.busSpeed) * U i
  let delay := E.area fun i j => d.fixedLoss / (S i * B i j) * U i
  let load := if split then E.scale (d.alight + d.board)
      (E.plus (E.demand d.pickup) (E.demand d.dropoff))
    else E.area (fun i j => (d.alight + d.board) * D i j)
  let fleet := E.plus (E.plus cruise delay) load
  let vh := if split then E.labor d.fleetRate fleet d.timeValue
    else E.scale (d.fleetRate / d.timeValue) fleet
  let base := E.plus (E.plus stop mile) vh
  let walk := E.area fun i j => (S i + B i j) / (4 * d.walkSpeed) * D i j
  let wp := E.area fun i j => (x.headP i / 2 +
      (if split then d.alight * S i * x.headP i * F d.pickup i 0 / 2
       else d.alight / 2 * S i * x.headP i * F d.pickup i 0) +
      d.toTrunk + d.trunk / 2) * d.pickup i j
  let wd := E.area fun i j => (d.toFeeder + x.headD i / 2 +
      (if split then d.board * S i * d.trunk * F d.dropoff i 0 / 2
       else d.board / 2 * S i * d.trunk * F d.dropoff i 0)) * d.dropoff i j
  let ct1 := E.area fun i j => (i+j) / d.busSpeed * D i j
  let ct2 := E.scale d.fixedLoss
    (E.area fun i j => (F d.pickup i j + F d.dropoff i j) / B i j)
  let ct3 := E.area fun i j => if split then
        S i * (d.board * x.headP i * d.pickup i j * F d.pickup i j +
          d.alight * x.headD i * d.dropoff i j * F d.dropoff i j)
      else d.board * S i * x.headP i * d.pickup i j * F d.pickup i j +
        d.alight * S i * x.headD i * d.dropoff i j * F d.dropoff i j
  if split then E.plus (E.plus (E.plus base walk) (E.plus wp wd)) (E.plus (E.plus ct1 ct2) ct3)
    else E.plus (E.plus (E.plus (E.plus (E.plus (E.plus base walk) wp) wd) ct1) ct2) ct3

theorem referenceFormula (d : GInput p) (x : GPlan p) :
    evaluate d x (ordinary d) false = (gold p).value d x := rfl

theorem submittedFormula (d : GInput p) (x : GPlan p) :
    evaluate d x (ordinary d) true = (submitted p).value d x := rfl

open scoped ENNReal
abbrev Cost := Option ℝ≥0∞

def addCost : Cost → Cost → Cost
  | some x, some y => some (x + y)
  | _, _ => none

def price (c : ℝ) : Cost → Cost
  | none => none
  | some v => if c = 0 ∧ v = ∞ then none else some (ENNReal.ofReal c * v)

theorem zeroTimesInfinity : price 0 (some ∞) = none := by simp [price]
theorem positiveTimesInfinity (c : ℝ) (h : 0 < c) : price c (some ∞) = some ∞ := by
  simp [price,h.ne', ENNReal.mul_top (ENNReal.ofReal_pos.mpr h).ne']

/-- Moving the positive time-value denominator past the fleet cost keeps
    both the zero-price undefined case and the positive-price infinite case. -/
theorem laborOrder (c t : ℝ) (ht : 0 < t) (v : Cost) :
    price (c/t) v = price (1/t) (price c v) := by
  have hn : 0 < (1:ℝ) / t := one_div_pos.mpr ht
  cases v with
  | none => rfl
  | some x =>
    by_cases h : c = 0
    · subst c
      by_cases hx : x = ∞
      · subst x
        simp [price]
      · simp [price,hx,hn.ne']
    · have hc := div_ne_zero h ht.ne'
      have eq : ENNReal.ofReal (c/t) = ENNReal.ofReal (1/t) * ENNReal.ofReal c := by
        rw [← ENNReal.ofReal_mul hn.le,one_div,mul_comm,div_eq_mul_inv]
      simp [price,h,hc,ht.ne',eq,mul_assoc]

theorem addAssoc (a b c : Cost) : addCost (addCost a b) c = addCost a (addCost b c) := by
  cases a <;> cases b <;> cases c <;> simp [addCost,add_assoc]

/-- Only line demand is integrated using ordinary reals: it is continuous
    on the compact service rectangle. Every cost uses the extended integral. -/
def extended (d : GInput p) : Eval Cost where
  plus := addCost
  scale := price
  labor := fun c v t => price (1/t) (price c v)
  line := fun f => some (∫⁻ i, ENNReal.ofReal (f i) ∂axis d.lengthRoad)
  area := fun f => some (∫⁻ z, ENNReal.ofReal (surface f z)
      ∂(axis d.lengthRoad).prod (axis d.widthRoad))
  demand := fun f => some (ENNReal.ofReal (linePair d f))

theorem positiveOn (l w : ℝ) (f : ℝ → ℝ → ℝ)
    (hf : ∀ i j, ((0 ≤ i ∧ i ≤ l) ∧ (0 ≤ j ∧ j ≤ w)) → 0 ≤ f i j) :
    0 ≤ᵐ[(axis l).prod (axis w)] surface f := by
  unfold axis
  rw [Measure.prod_restrict]
  exact (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)).mono
    (fun z hz => hf z.1 z.2 hz)

/-- Compactness and Fubini justify (14), even when other charges diverge. -/
theorem loading (d : GInput p) (ha : valid (realize d)) :
    (extended (realize d)).area
      (fun i j => (d.alight + d.board) * (d.pickup i j + d.dropoff i j)) =
    price (d.alight + d.board)
      (addCost ((extended (realize d)).demand d.pickup)
               ((extended (realize d)).demand d.dropoff)) := by
  obtain ⟨⟨_,_,_,_,_,_,_,a,b,_⟩,⟨hf,hg⟩,nn⟩ := ha
  have hc : 0 ≤ d.alight + d.board := add_nonneg a b
  have hf' := positiveOn d.lengthRoad d.widthRoad d.pickup (fun i j z => (nn i j z).1)
  have hg' := positiveOn d.lengthRoad d.widthRoad d.dropoff (fun i j z => (nn i j z).2)
  have fp : 0 ≤ linePair (realize d) d.pickup :=
    (integral_nonneg_of_ae hf').trans_eq (integral_prod _ (onBox _ _ d.pickup hf))
  have gp : 0 ≤ linePair (realize d) d.dropoff :=
    (integral_nonneg_of_ae hg').trans_eq (integral_prod _ (onBox _ _ d.dropoff hg))
  let c := d.alight + d.board
  let u := fun i j => c * (d.pickup i j + d.dropoff i j)
  have r := productRules d
  have ui := r.finite _ (r.scale c _ (r.add _ _ hf hg))
  have up := positiveOn d.lengthRoad d.widthRoad u (fun i j z =>
    mul_nonneg hc (add_nonneg (nn i j z).1 (nn i j z).2))
  have m : (realize d).areaIntegral d.lengthRoad d.widthRoad u =
      c * (linePair (realize d) d.pickup + linePair (realize d) d.dropoff) :=
    (r.hom c _ (r.add _ _ hf hg)).trans (congrArg (c * ·) (r.sum _ _ hf hg))
  have z : ENNReal.ofReal ((realize d).areaIntegral d.lengthRoad d.widthRoad u) =
      ∫⁻ v, ENNReal.ofReal (surface u v) ∂(axis d.lengthRoad).prod (axis d.widthRoad) :=
    ofReal_integral_eq_lintegral_ofReal ui up
  change some (∫⁻ v, ENNReal.ofReal (surface u v) ∂(axis d.lengthRoad).prod (axis d.widthRoad)) =
    price c (addCost (some (ENNReal.ofReal (linePair (realize d) d.pickup)))
      (some (ENNReal.ofReal (linePair (realize d) d.dropoff))))
  rw [← z,m]
  simp only [addCost]
  rw [← ENNReal.ofReal_add fp gp, ENNReal.ofReal_mul hc]
  simp [price]

theorem equalCost (d : GInput p) (ha : valid (realize d)) (x : GPlan p) :
    evaluate (realize d) x (extended (realize d)) false =
    evaluate (realize d) x (extended (realize d)) true := by
  have m := loading d ha
  change (extended (realize d)).area
      (fun i j => ((realize d).alight + (realize d).board) *
        ((realize d).pickup i j + (realize d).dropoff i j)) = _ at m
  simp only [evaluate,Bool.false_eq_true,if_false,if_true,half,ride]
  rw [m]
  have ht : 0 < (realize d).timeValue := ha.1.2.2.2.2.2.1
  simp only [extended,addAssoc,laborOrder (realize d).fleetRate _ ht] <;> rfl

/-- Keep physical feasibility distinct from membership in the objective
    domain. The latter excludes undefined costs but retains +∞. -/
def paper (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) Cost where
  Raw := fun _ => GPlan p
  accepts := fun d => valid (realize d)
  feasible := fun d x => physical (realize d) x ∧
    evaluate (realize d) x (extended (realize d)) false ≠ none
  observe := fun d x => (gold p).observe (realize d) x
  value := fun d x => evaluate (realize d) x (extended (realize d)) false
  sense := (gold p).sense

def answer (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) Cost where
  Raw := fun _ => GPlan p
  accepts := fun d => valid (realize d)
  feasible := fun d x => (submitted p).feasible (realize d) x ∧
    evaluate (realize d) x (extended (realize d)) true ≠ none
  observe := fun d x => (submitted p).observe (realize d) x
  value := fun d x => evaluate (realize d) x (extended (realize d)) true
  sense := (submitted p).sense

theorem admissible (d : GInput p) (ha : valid (realize d)) (x : GPlan p) :
    (paper p).feasible d x ↔ (answer p).feasible d x := by
  simp only [paper,answer,physicalIff,equalCost d ha x]
end Feeder
open Feeder

theorem effective (p : GParam) : PlanGraph.Equivalent (paper p) (answer p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d h x hx
    exact ⟨x,(admissible d h x).mp hx,rfl,(equalCost d h x).symm⟩
  · intro d h x hx
    exact ⟨x,(admissible d h x).mpr hx,rfl,equalCost d h x⟩
example (p : GParam) : PlanGraph.Equivalent (paper p) (answer p) := effective p

end
#print axioms Feeder.publicScope
#print axioms Feeder.inputs
#print axioms Feeder.referenceFormula
#print axioms Feeder.submittedFormula
#print axioms Feeder.zeroTimesInfinity
#print axioms Feeder.positiveTimesInfinity
#print axioms Feeder.laborOrder
#print axioms effective

#check effective
