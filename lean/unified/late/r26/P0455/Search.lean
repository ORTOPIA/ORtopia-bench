
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.ENNReal.Real
import Mathlib.Data.Set.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
-- Audited reusable declarations from the r19 local typed submission.

namespace ModelJudge
set_option autoImplicit false

inductive Sense where
  | min | max
  deriving DecidableEq, Repr

/-- I is the common space of possible inputs, P the business decisions with
    their identities and units, and V the exact reported objective value.
    Each model owns its raw decision type, which may include private auxiliaries. -/
structure Model (I P V : Type) where
  Raw : I → Type
  accepts : I → Prop
  feasible : (i : I) → Raw i → Prop
  observe : (i : I) → Raw i → P
  value : (i : I) → Raw i → V
  sense : Sense

end ModelJudge



namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

open MeasureTheory
structure Parameter where
  Outcome : Type
  allEvents : MeasurableSpace Outcome
attribute [instance] Parameter.allEvents

structure Input (p : Parameter) where
  -- Fixed martingale law at the time-zero negotiation.
  law : Measure p.Outcome
  market : ℝ → p.Outcome → ℝ
  size : p.Outcome → ℝ
  cost : ℝ → ℝ
  forecast : ℝ → p.Outcome → ℝ
  finish : ℝ
  procurement : ℝ
  budget : ℝ
  slope : ℝ
def history {p : Parameter} (d : Input p) (t : ℝ) : MeasurableSpace p.Outcome :=
  ⨆ s : {s : ℝ // 0 ≤ s ∧ s ≤ t}, MeasurableSpace.comap (d.market s.val) inferInstance
structure Plan (p : Parameter) where
  price : p.Outcome → ℝ
  multiplier : ℝ
-- Record expected profit on each time-zero event. For integrable profits,
-- equality on these events is exactly equality of conditional means a.s.
-- Keeping the event masses avoids choosing versions on null sets.
abbrev Value (p : Parameter) := Set p.Outcome → ℝ
def ordered {p : Parameter} (d : Input p) (x : Plan p) (w : p.Outcome) : ℝ :=
  max 0 ((d.forecast d.procurement w-x.price w*(1+x.multiplier))/(2*d.slope))
def payment {p : Parameter} (d : Input p) (x : Plan p) (w : p.Outcome) :=
  x.price w * ordered d x w
def profit {p : Parameter} (d : Input p) (x : Plan p) (w : p.Outcome) :=
  (x.price w-d.cost d.procurement) * ordered d x w

def validInput {p : Parameter} (d : Input p) : Prop :=
  IsProbabilityMeasure d.law ∧ 0 < d.finish ∧ 0 ≤ d.procurement ∧ d.procurement ≤ d.finish ∧ 0 < d.slope ∧
  (∀ w, 0 ≤ d.size w) ∧ Measurable d.size ∧ Integrable d.size d.law ∧
  ¬@Measurable _ _ (history d d.finish) _ d.size ∧
  (∀ t, 0 ≤ t → t ≤ d.finish →
    @Measurable _ _ (history d t) _ (d.forecast t) ∧ Integrable (d.forecast t) d.law ∧
    (∀ w, d.cost t ≤ d.forecast t w) ∧
    (∀ a : Set p.Outcome, @MeasurableSet _ (history d t) a →
      (∫ w in a, d.forecast t w ∂d.law) = ∫ w in a, d.size w ∂d.law) ∧
    Measurable (d.market t) ∧ Integrable (d.market t) d.law) ∧
  (∀ s t, 0 ≤ s → s ≤ t → t ≤ d.finish → d.cost s ≤ d.cost t ∧
    ∀ a : Set p.Outcome, @MeasurableSet _ (history d s) a →
      (∫ w in a, d.market t w ∂d.law) = ∫ w in a, d.market s w ∂d.law) ∧
  -- Under independence every conditional mean would be constant; the paper's
  -- primitive demand and returns are dependent even if a particular conditional mean is flat.
  ¬(∀ a : Set p.Outcome, @MeasurableSet _ (history d d.finish) a → ∀ b : Set ℝ, MeasurableSet b →
     d.law (a ∩ d.size ⁻¹' b) = d.law a * d.law (d.size ⁻¹' b))

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := validInput
  feasible := fun d x => 0 ≤ x.multiplier ∧ (∀ w, 0 ≤ x.price w) ∧
    @Measurable _ _ (history d d.procurement) _ x.price ∧ Integrable (payment d x) d.law ∧
    Integrable (profit d x) d.law ∧
    ∀ a : Set p.Outcome, @MeasurableSet _ (history d 0) a →
      (∫ w in a, payment d x w ∂d.law) ≤ ∫ _w in a, d.budget ∂d.law
  observe := fun _ x => x
  value := fun d x a => by
    classical
    exact if @MeasurableSet _ (history d 0) a then ∫ w in a, profit d x w ∂d.law else 0
  sense := .max

end
end WholeReference

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
abbrev GParam := WholeReference.Parameter
abbrev GInput := WholeReference.Input
abbrev GPlan := WholeReference.Plan
abbrev GValue (p : GParam) := WholeReference.Value p
end

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
def submitted (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) where
  Raw := fun d => (GPlan p)
  accepts := fun _ => True
  feasible := fun d x => ((letI : MeasurableSpace (WholeReference.Parameter.Outcome p) := (WholeReference.Parameter.allEvents p); (((WholeReference.Plan.multiplier x) ≥ ((0) : (ℝ))) ∧ (((WholeReference.Input.law d) (setOf (fun v20 : (WholeReference.Parameter.Outcome p) => (((WholeReference.Plan.price x) v20) < ((0) : (ℝ)))))) = ((0) : (ENNReal))) ∧ (∀ v34 : (ℝ), (∀ v36 : ((Set (WholeReference.Parameter.Outcome p)) → (Prop)), ((((v36 (setOf (fun v48 : (WholeReference.Parameter.Outcome p) => (True)))) ∧ (∀ v52 : (Set (WholeReference.Parameter.Outcome p)), ((v36 v52) → (v36 (setOf (fun v63 : (WholeReference.Parameter.Outcome p) => (¬ (v63 ∈ v52))))))) ∧ (∀ v70 : ((Nat) → (Set (WholeReference.Parameter.Outcome p))), ((∀ v77 : (Nat), (v36 (v70 v77))) → (v36 (setOf (fun v87 : (WholeReference.Parameter.Outcome p) => (∃ v90 : (Nat), (v87 ∈ (v70 v90))))))))) ∧ (∀ v97 : (ℝ), (∀ v99 : (ℝ), (((v97 ≥ ((0) : (ℝ))) ∧ (v97 ≤ (WholeReference.Input.procurement d))) → (v36 (setOf (fun v115 : (WholeReference.Parameter.Outcome p) => (((WholeReference.Input.market d) v97 v115) ≤ v99)))))))) → (v36 (setOf (fun v128 : (WholeReference.Parameter.Outcome p) => (((WholeReference.Plan.price x) v128) ≤ v34))))))))) ∧ (letI : MeasurableSpace (WholeReference.Parameter.Outcome p) := (WholeReference.Parameter.allEvents p); (∀ v142 : (Set (WholeReference.Parameter.Outcome p)), ((∀ v147 : ((Set (WholeReference.Parameter.Outcome p)) → (Prop)), ((((v147 (setOf (fun v159 : (WholeReference.Parameter.Outcome p) => (True)))) ∧ (∀ v163 : (Set (WholeReference.Parameter.Outcome p)), ((v147 v163) → (v147 (setOf (fun v174 : (WholeReference.Parameter.Outcome p) => (¬ (v174 ∈ v163))))))) ∧ (∀ v181 : ((Nat) → (Set (WholeReference.Parameter.Outcome p))), ((∀ v188 : (Nat), (v147 (v181 v188))) → (v147 (setOf (fun v198 : (WholeReference.Parameter.Outcome p) => (∃ v201 : (Nat), (v198 ∈ (v181 v201))))))))) ∧ (∀ v208 : (ℝ), (∀ v210 : (ℝ), (((v208 ≥ ((0) : (ℝ))) ∧ (v208 ≤ ((0) : (ℝ)))) → (v147 (setOf (fun v227 : (WholeReference.Parameter.Outcome p) => (((WholeReference.Input.market d) v208 v227) ≤ v210)))))))) → (v147 v142))) → ((∫ v241 : (WholeReference.Parameter.Outcome p), (if (v241 ∈ v142) then (((WholeReference.Plan.price x) v241) * (max ((((WholeReference.Input.forecast d) (WholeReference.Input.procurement d) v241) - ((((1) : (ℝ)) + (WholeReference.Plan.multiplier x)) * ((WholeReference.Plan.price x) v241))) / (((2) : (ℝ)) * (WholeReference.Input.slope d))) ((0) : (ℝ)))) else ((0) : (ℝ))) ∂(WholeReference.Input.law d)) ≤ ((WholeReference.Input.budget d) * (ENNReal.toReal ((WholeReference.Input.law d) v142))))))))
  observe := fun d x => x
  value := fun d x => (fun v295 : (Set (WholeReference.Parameter.Outcome p)) => (letI : MeasurableSpace (WholeReference.Parameter.Outcome p) := (WholeReference.Parameter.allEvents p); (if (∀ v305 : ((Set (WholeReference.Parameter.Outcome p)) → (Prop)), ((((v305 (setOf (fun v317 : (WholeReference.Parameter.Outcome p) => (True)))) ∧ (∀ v321 : (Set (WholeReference.Parameter.Outcome p)), ((v305 v321) → (v305 (setOf (fun v332 : (WholeReference.Parameter.Outcome p) => (¬ (v332 ∈ v321))))))) ∧ (∀ v339 : ((Nat) → (Set (WholeReference.Parameter.Outcome p))), ((∀ v346 : (Nat), (v305 (v339 v346))) → (v305 (setOf (fun v356 : (WholeReference.Parameter.Outcome p) => (∃ v359 : (Nat), (v356 ∈ (v339 v359))))))))) ∧ (∀ v366 : (ℝ), (∀ v368 : (ℝ), (((v366 ≥ ((0) : (ℝ))) ∧ (v366 ≤ ((0) : (ℝ)))) → (v305 (setOf (fun v385 : (WholeReference.Parameter.Outcome p) => (((WholeReference.Input.market d) v366 v385) ≤ v368)))))))) → (v305 v295))) then (∫ v398 : (WholeReference.Parameter.Outcome p), (if (v398 ∈ v295) then ((((WholeReference.Plan.price x) v398) - ((WholeReference.Input.cost d) (WholeReference.Input.procurement d))) * (max ((((WholeReference.Input.forecast d) (WholeReference.Input.procurement d) v398) - ((((1) : (ℝ)) + (WholeReference.Plan.multiplier x)) * ((WholeReference.Plan.price x) v398))) / (((2) : (ℝ)) * (WholeReference.Input.slope d))) ((0) : (ℝ)))) else ((0) : (ℝ))) ∂(WholeReference.Input.law d)) else ((0) : (ℝ)))))
  sense := ModelJudge.Sense.max
end

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 6400
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
-- import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
-- import Mathlib.MeasureTheory.Integral.SetIntegral
open WholeReference MeasureTheory Set Filter
namespace Contract
variable {p : GParam}

def event (d : Input p) (t : ℝ) (a : Set p.Outcome) :=
  ∀ f : Set p.Outcome → Prop,
    ((f { _w | True } ∧
      (∀ s, f s → f {w | w ∉ s}) ∧
      (∀ u : ℕ → Set p.Outcome, (∀ n, f (u n)) → f {w | ∃ n, w ∈ u n})) ∧
      (∀ s z, (s ≥ 0 ∧ s ≤ t) → f {w | d.market s w ≤ z})) → f a

theorem gen (d : Input p) (t : ℝ) (a : Set p.Outcome) :
    event d t a ↔ @MeasurableSet _ (history d t) a := by
  have ue (u : ℕ → Set p.Outcome) : (⋃ n, u n) = {w | ∃ n, w ∈ u n} := by
    ext w; simp
  constructor
  · intro h
    letI m := history d t
    apply h MeasurableSet
    refine ⟨⟨MeasurableSet.univ,fun _ hs => hs.compl,?_⟩,?_⟩
    · intro u hu
      rw [←ue]
      exact MeasurableSet.iUnion hu
    · intro s z hs
      have hm : Measurable (d.market s) := by
        rw [measurable_iff_comap_le]
        exact le_iSup (fun j : {u : ℝ // 0 ≤ u ∧ u ≤ t} =>
          MeasurableSpace.comap (d.market j.val) inferInstance) ⟨s,hs⟩
      exact hm measurableSet_Iic
  · rintro ha f ⟨⟨all,compl,union⟩,below⟩
    have emp : f ∅ := by
      have he : ({w : p.Outcome | w ∉ ({_w | True} : Set p.Outcome)} : Set p.Outcome) = ∅ := by
        ext w;simp
      rw [← he]
      exact compl _ all
    letI m : MeasurableSpace p.Outcome :=
      ⟨f,emp,compl,fun u hu => by rw [ue]; exact union u hu⟩
    have le : history d t ≤ m := by
      apply iSup_le
      intro j
      exact (measurable_of_Iic (f:=d.market j.val)
        (fun z => below j.val z j.property)).comap_le
    exact le _ ha

theorem histLe (d : Input p) (hd : validInput d) (t : ℝ) (ht : t ≤ d.finish) :
    history d t ≤ p.allEvents := by
  apply iSup_le
  intro j
  exact (hd.2.2.2.2.2.2.2.2.2.1 _ j.property.1 (j.property.2.trans ht)).2.2.2.2.1.comap_le

theorem budget (d : Input p) (hd : validInput d) (x : Plan p)
    (a : Set p.Outcome) (ha : @MeasurableSet _ (history d 0) a) :
    ((∫ w, if w ∈ a then x.price w * max ((d.forecast d.procurement w -
      (1+x.multiplier)*x.price w)/(2*d.slope)) 0 else 0 ∂d.law) ≤
      d.budget * (d.law a).toReal) ↔
    ((∫ w in a, payment d x w ∂d.law) ≤ ∫ _w in a, d.budget ∂d.law) := by
  have e : MeasurableSet a := histLe d hd _ hd.2.1.le _ ha
  rw [← integral_indicator e,setIntegral_const,smul_eq_mul,mul_comm d.budget]
  simp only [Set.indicator,payment,ordered]
  simp [max_comm,mul_comm]

theorem menu (d : Input p) (x : Plan p) :
    (∀ z, event d d.procurement {w | x.price w ≤ z}) ↔
    @Measurable _ _ (history d d.procurement) _ x.price := by
  letI := history d d.procurement
  simp only [gen]
  exact ⟨fun h => measurable_of_Iic h,fun h _ => h measurableSet_Iic⟩

def admissible (d : Input p) (x : Plan p) :=
  (0 ≤ x.multiplier ∧ d.law {w | x.price w < 0} = 0 ∧
    (∀ z, event d d.procurement {w | x.price w ≤ z})) ∧
  ∀ a, event d 0 a →
    (∫ w, if w ∈ a then x.price w * max ((d.forecast d.procurement w -
      (1+x.multiplier)*x.price w)/(2*d.slope)) 0 else 0 ∂d.law) ≤
      d.budget * (d.law a).toReal

theorem raw (d : Input p) (x : Plan p) :
    (submitted p).feasible d x ↔ admissible d x := by
  rfl

theorem value (d : Input p) (hd : (gold p).accepts d) (x : Plan p) :
    (submitted p).value d x = (gold p).value d x := by
  funext a
  have he : event d 0 a ↔ @MeasurableSet _ (history d 0) a := gen d 0 a
  let v := ∫ w, if w ∈ a then (x.price w-d.cost d.procurement) *
    max ((d.forecast d.procurement w-(1+x.multiplier)*x.price w)/(2*d.slope)) 0 else 0 ∂d.law
  have eval : (submitted p).value d x a = (if event d 0 a then v else 0) := by
    simp only [submitted,event,v]
  rw [eval]
  by_cases h : event d 0 a
  · rw [if_pos h]
    have hm := he.mp h
    simp only [gold,WholeReference.model,if_pos hm]
    rw [← integral_indicator (show MeasurableSet a from histLe d hd _ hd.2.1.le _ hm)]
    simp [v,Set.indicator,profit,ordered,max_comm,mul_comm]
  · simp only [if_neg h,gold,WholeReference.model,if_neg (mt he.mpr h)]

def clean (x : Plan p) : Plan p := ⟨fun w => max (x.price w) 0,x.multiplier⟩
theorem finiteTransfer (d : Input p) (hd : (gold p).accepts d) (x : Plan p)
    (hx : (submitted p).feasible d x)
    (hw : Integrable (payment d x) d.law) (hu : Integrable (profit d x) d.law) :
    (gold p).feasible d (clean x) ∧ (clean x).price =ᵐ[d.law] x.price ∧
      (gold p).value d (clean x) = (submitted p).value d x := by
  obtain ⟨⟨l,z,m⟩,b⟩ := (raw d x).mp hx
  have ae : (clean x).price =ᵐ[d.law] x.price := by
    have h : ∀ᵐ w ∂d.law, ¬ x.price w < 0 := by
      rw [ae_iff]
      simpa using z
    filter_upwards [h] with w hn
    exact max_eq_left (le_of_not_gt hn)
  have wp : payment d (clean x) =ᵐ[d.law] payment d x := by
    filter_upwards [ae] with w h
    simp only [payment,ordered,h]
    rfl
  have up : profit d (clean x) =ᵐ[d.law] profit d x := by
    filter_upwards [ae] with w h
    simp only [profit,ordered,h]
    rfl
  have hm : @Measurable _ _ (history d d.procurement) _ (clean x).price := by
    letI := history d d.procurement
    exact ((menu d x).mp m).max measurable_const
  refine ⟨⟨l,fun _ => le_max_right _ _,hm,
    hw.congr wp.symm,hu.congr up.symm,?_⟩,ae,?_⟩
  · intro a ha
    change (∫ w in a, payment d (clean x) w ∂d.law) ≤ _
    rw [integral_congr_ae (wp.filter_mono (ae_mono Measure.restrict_le_self))]
    exact (budget d hd x a ha).mp (b a ((gen _ _ _).mpr ha))
  · rw [value d hd x]
    funext a
    simp only [gold,WholeReference.model]
    split
    · exact integral_congr_ae (up.filter_mono (ae_mono Measure.restrict_le_self))
    · rfl
end Contract
open Contract
theorem exchange (p : GParam) (d : GInput p) (hd : (gold p).accepts d) (x : Plan p) :
    ((gold p).feasible d x → (submitted p).feasible d x ∧ clean x = x) ∧
    ((submitted p).feasible d x → Integrable (payment d x) d.law →
      Integrable (profit d x) d.law → (gold p).feasible d (clean x) ∧
      (clean x).price =ᵐ[d.law] x.price ∧
      (gold p).value d (clean x) = (submitted p).value d x) := by
  refine ⟨?_,finiteTransfer d hd x⟩
  intro h
  obtain ⟨l,pos,m,_,_,b⟩ := h
  have e : {w | x.price w < 0} = ∅ := by
    ext w
    simp [pos]
  refine ⟨(raw d x).mpr ⟨⟨l,by rw [e,measure_empty],(menu _ _).mpr m⟩,?_⟩,?_⟩
  · intro a ha
    have hm := (gen _ _ _).mp ha
    exact (budget d hd x a hm).mpr (b a hm)
  · have hp : (fun w => max (x.price w) 0) = x.price := funext (fun w => max_eq_left (pos w))
    simp [clean,hp]

namespace Contract
variable {p : GParam}
/-- A finite conditional budget must in particular bound the whole-space
    nonnegative payment integral. This prevents the totalized real integral
    on a non-integrable payment from being interpreted as a zero payment. -/
def budgetDomain (d : Input p) (x : Plan p) :=
  (∫⁻ w, ENNReal.ofReal (payment d x w) ∂d.law) ≤ ENNReal.ofReal d.budget

theorem enough (d : Input p) (hd : validInput d) (x : Plan p)
    (h : (submitted p).feasible d x) (hb : budgetDomain d x) :
    Integrable (payment d x) d.law ∧ Integrable (profit d x) d.law := by
  obtain ⟨⟨l,z,m⟩,_⟩ := (raw d x).mp h
  have nn : ∀ᵐ w ∂d.law, 0 ≤ x.price w := by
    rw [ae_iff]
    simpa using z
  have qn (w : p.Outcome) : 0 ≤ ordered d x w := le_max_left _ _
  have pn : 0 ≤ᵐ[d.law] payment d x :=
    nn.mono (fun w hw => mul_nonneg hw (qn w))
  have hsub := histLe d hd d.procurement hd.2.2.2.1
  have px : Measurable x.price := ((menu d x).mp m).mono hsub le_rfl
  have f := hd.2.2.2.2.2.2.2.2.2.1 d.procurement hd.2.2.1 hd.2.2.2.1
  have fm : Measurable (d.forecast d.procurement) := f.1.mono hsub le_rfl
  have qm : Measurable (ordered d x) :=
    measurable_const.max ((fm.sub (px.mul measurable_const)).div_const _)
  have pay : Integrable (payment d x) d.law :=
    ⟨(px.mul qm).aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal pn).mpr
      (lt_of_le_of_lt hb ENNReal.ofReal_lt_top)⟩
  have qi : Integrable (ordered d x) d.law := by
    refine Integrable.mono' (f.2.1.norm.div_const (2*d.slope)) qm.aestronglyMeasurable ?_
    filter_upwards [nn] with w hw
    have den : 0 < 2*d.slope := mul_pos (by norm_num) hd.2.2.2.2.1
    rw [Real.norm_eq_abs,abs_of_nonneg (qn w)]
    apply max_le
    · exact div_nonneg (norm_nonneg _) den.le
    · apply div_le_div_of_nonneg_right _ den.le
      rw [Real.norm_eq_abs]
      exact (sub_le_self _ (mul_nonneg hw (add_nonneg zero_le_one l))).trans (le_abs_self _)
  refine ⟨pay,?_⟩
  have eq : profit d x = (fun w => payment d x w - d.cost d.procurement * ordered d x w) := by
    funext w
    simp [payment,profit,sub_mul]
  rw [eq]
  exact pay.sub (qi.const_mul _)

theorem necessary (d : Input p) (hd : validInput d) (x : Plan p)
    (hx : (gold p).feasible d x) : budgetDomain d x := by
  haveI : IsProbabilityMeasure d.law := hd.1
  have h := hx.2.2.2.2.2 Set.univ (by exact @MeasurableSet.univ _ (history d 0))
  have nn : 0 ≤ᵐ[d.law] payment d x :=
    eventually_of_forall (fun w => mul_nonneg (hx.2.1 w) (le_max_left _ _))
  unfold budgetDomain
  rw [← ofReal_integral_eq_lintegral_ofReal hx.2.2.2.1 nn]
  apply ENNReal.ofReal_le_ofReal
  simpa using h

def original (p : GParam) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := (submitted p).Raw
  accepts := (submitted p).accepts
  observe := fun _ x => clean x
  feasible := fun d x => (submitted p).feasible d x ∧ budgetDomain d x
  value := (submitted p).value
  sense := (submitted p).sense
end Contract

end

-- binaryTree, quotes, masses, replicate, financeable, funding.
-- Each leaf payment is w*y, constant across the two residual demand
-- states. A node holds theta shares over the next jump and cash C.
namespace Hedge
noncomputable section
inductive Tree where
  | leaf (x w y : ℝ)
  | node (x p : ℝ) (l r : Tree)
def price : Tree → ℝ
  | .leaf x _ _ => x
  | .node x _ _ _ => x
def cost : Tree → ℝ
  | .leaf _ w y => w*y
  | .node _ p l r => p*cost l+(1-p)*cost r
def fair : Tree → Prop
  | .leaf x w y => 0<x ∧ 0≤w ∧ 0≤y
  | .node x p l r => 0<x ∧ 0<p ∧ p<1 ∧ price l≠price r ∧
      x=p*price l+(1-p)*price r ∧ fair l ∧ fair r
def funded : Tree → ℝ → Prop
  | .leaf _ w y, D => w*y≤D
  | .node x _ l r, D => ∃ C θ : ℝ, C+θ*x=D ∧
      funded l (C+θ*price l) ∧ funded r (C+θ*price r)
theorem financeable (t : Tree) (h : fair t) (D : ℝ) : funded t D ↔ cost t ≤ D := by
  induction t generalizing D with
  | leaf => exact Iff.rfl
  | node x p l r ihl ihr =>
    obtain ⟨_,hp,hp1,ne,quote,hl,hr⟩ := h
    have hq : 0 ≤ 1-p := by linarith
    rw [funded,cost]
    constructor
    · rintro ⟨C,θ,hD,hL,hR⟩
      have b := add_le_add
        (mul_le_mul_of_nonneg_left ((ihl hl _).mp hL) hp.le)
        (mul_le_mul_of_nonneg_left ((ihr hr _).mp hR) hq)
      apply b.trans_eq
      rw [← hD,quote]
      ring
    · intro top
      let θ := (cost r-cost l)/(price r-price l)
      have e : θ*(price r-price l)=cost r-cost l := div_mul_cancel₀ _ (sub_ne_zero.mpr ne.symm)
      refine ⟨D-θ*x,θ,by ring,(ihl hl _).mpr ?_,(ihr hr _).mpr ?_⟩
      · rw [quote]
        linarith [congrArg (fun z => (1-p)*z) e]
      · rw [quote]
        linarith [congrArg (fun z => p*z) e]
-- Subtracting the initial budget from every cash balance gives zero
-- initial trading capital, without changing security holdings.
def selfFinancing (B : ℝ) : Tree → ℝ → Prop
  | .leaf _ w y, G => w*y≤B+G
  | .node x _ l r, G => ∃ C θ : ℝ, C+θ*x=G ∧
      selfFinancing B l (C+θ*price l) ∧ selfFinancing B r (C+θ*price r)
theorem shift (B : ℝ) (t : Tree) (G : ℝ) : selfFinancing B t G ↔ funded t (B+G) := by
  induction t generalizing G with
  | leaf => exact Iff.rfl
  | node x p l r L R =>
    rw [selfFinancing,funded]
    constructor
    · rintro ⟨C,θ,h,a,b⟩
      refine ⟨B+C,θ,by linarith,?_,?_⟩
      · rw [add_assoc];exact (L _).mp a
      · rw [add_assoc];exact (R _).mp b
    · rintro ⟨C,θ,h,a,b⟩
      refine ⟨C-B,θ,by linarith,(L _).mpr ?_,(R _).mpr ?_⟩
      · rwa [show B+(C-B+θ*price l)=C+θ*price l by ring]
      · rwa [show B+(C-B+θ*price r)=C+θ*price r by ring]
theorem zeroCapital (B : ℝ) (t : Tree) (h : fair t) : selfFinancing B t 0 ↔ cost t ≤ B := by
  rw [shift,add_zero,financeable t h]
#print axioms zeroCapital
#print axioms exchange
end
end Hedge

namespace Funding
noncomputable section
open WholeReference Contract MeasureTheory
variable {Ω Strategy : Type}
abbrev Claim (Ω : Type) := Ω → ℝ
-- A positive conditional valuation with a complete market as specified
-- in 'complete'. Strategies are admissible predictable integrands.
structure Market (Ω Strategy : Type) where
  τ : ℝ
  nonneg : 0≤τ
  admissible : Claim Ω → Prop
  E : ℝ → Claim Ω → Claim Ω
  gain : Strategy → ℝ → Claim Ω
  constant : ∀ b, admissible (fun _ => b)
  endTime : ∀ Y, admissible Y → E τ Y=Y
  center : ∀ Y, admissible Y → admissible (Y-E 0 Y)
  shift : ∀ Y, admissible Y → ∀ t, 0≤t → t≤τ → E t (Y-E 0 Y)=E t Y-E 0 Y
  cash : ∀ Y, admissible Y → ∀ b : ℝ, E 0 (fun w => b+Y w) = fun w => b+E 0 Y w
  mono : ∀ Y Z, admissible Y → admissible Z → (∀ w, Y w≤Z w) → ∀ w, E 0 Y w≤E 0 Z w
  add : ∀ Y, admissible Y → ∀ b : ℝ, admissible (fun w => b+Y w)
  complete : ∀ Y, admissible Y → ∃ θ, ∀ t, 0≤t → t≤τ → E t Y = E 0 Y + gain θ t
def financed (M : Market Ω Strategy) (Y : Claim Ω) (B : ℝ) :=
  ∃ θ, M.admissible (M.gain θ M.τ) ∧ M.gain θ 0=0 ∧
    (∀ t, 0≤t → t≤M.τ → M.gain θ t=M.E t (M.gain θ M.τ)) ∧
    (∀ w, Y w≤B+M.gain θ M.τ w)
theorem limitExactly (M : Market Ω Strategy) (Y : Claim Ω) (hY : M.admissible Y) (B : ℝ) :
    financed M Y B ↔ ∀ w, M.E 0 Y w ≤ B := by
  constructor
  · rintro ⟨θ,term,h0,eq,aff⟩ w
    have z := M.mono Y _ hY (M.add _ term B) aff w
    rw [M.cash _ term B,←eq 0 le_rfl M.nonneg,h0] at z
    simpa using z
  · intro h
    obtain ⟨θ,hθ⟩ := M.complete Y hY
    have g (t : ℝ) (a : 0≤t) (b : t≤M.τ) : M.gain θ t=M.E t Y-M.E 0 Y := by
      rw [hθ t a b,add_sub_cancel_left]
    have z : M.gain θ M.τ=Y-M.E 0 Y := by rw [g _ M.nonneg le_rfl, M.endTime _ hY]
    refine ⟨θ,by rw [z];exact M.center _ hY,by rw [g _ le_rfl M.nonneg,sub_self],?_,?_⟩
    · intro t a b
      rw [z,M.shift Y hY t a b,g _ a b]
    · intro w
      rw [z,Pi.sub_apply]
      linarith [h w]
variable {p : GParam}
theorem producer (d : GInput p) (hd : validInput d) (plan : Plan p) (v : Value p) :
    ((gold p).feasible d plan ∧ (gold p).value d plan=v) ↔
    ∃ x : Plan p, (original p).feasible d x ∧ clean x=plan ∧ (submitted p).value d x=v := by
  constructor
  · rintro ⟨h,hv⟩
    obtain ⟨a,e⟩ := (exchange p d hd plan).1 h
    have h' := (exchange p d hd plan).2 a h.2.2.2.1 h.2.2.2.2.1
    refine ⟨plan,⟨a,necessary d hd plan h⟩,e,?_⟩
    exact h'.2.2.symm.trans (by rw [e];exact hv)
  · rintro ⟨x,⟨h,b⟩,rfl,rfl⟩
    obtain ⟨a,c⟩ := enough d hd x h b
    obtain ⟨f,_,v⟩ := (exchange p d hd x).2 h a c
    exact ⟨f,v⟩
#print axioms producer
#print axioms limitExactly
end
end Funding
namespace ResponseLoss
noncomputable section
open WholeReference
variable {Ω Strategy : Type}
def negotiated (T τ slope B : ℝ) (c : ℝ → ℝ) :=
  0<T ∧ 0≤τ ∧ τ≤T ∧ 0≤B ∧ 0<slope ∧ ∀ s t, 0≤s → s<t → t≤T → c s<c t
def income (a ξ w y : ℝ) := (a-ξ*y-w)*y
def follower [MeasurableSpace Ω] (M : Funding.Market Ω Strategy) (B : ℝ) (w y : Funding.Claim Ω) :=
  (∀ ω, 0≤y ω) ∧ Measurable y ∧ Funding.financed M (w*y) B
def retailer [MeasurableSpace Ω] (M : Funding.Market Ω Strategy) (B : ℝ) (w a : Funding.Claim Ω) (ξ : ℝ) (y : Funding.Claim Ω) :=
  follower M B w y ∧
  ∀ z, follower M B w z → ∀ ω, M.E 0 (fun u => income (a u) ξ (w u) (z u)) ω ≤
    M.E 0 (fun u => income (a u) ξ (w u) (y u)) ω
-- The given procurement formula maximizes the adjusted pointwise
-- objective. This does not force a new multiplier equation on the leader.
def q (a ξ w adjustment : ℝ) := max 0 ((a-(1+adjustment)*w)/(2*ξ))
theorem loss (a ξ w adjustment y : ℝ) (hx : 0<ξ) (hy : 0≤y) :
    income a ξ w y-adjustment*w*y+ξ*(y-q a ξ w adjustment)^2 ≤
      income a ξ w (q a ξ w adjustment)-adjustment*w*q a ξ w adjustment := by
  have pos : 0<2*ξ := by linarith
  unfold q income
  rw [max_def]
  split
  · let x := (a-(1+adjustment)*w)/(2*ξ)
    have e : x*(2*ξ)=a-(1+adjustment)*w := div_mul_cancel₀ _ (ne_of_gt pos)
    change (a-ξ*y-w)*y-adjustment*w*y+ξ*(y-x)^2 ≤ (a-ξ*x-w)*x-adjustment*w*x
    linarith [congrArg (fun z => z*(y-x)) e]
  · rename_i h
    have hn := (div_lt_iff pos).mp (lt_of_not_ge h)
    have b := mul_nonpos_of_nonpos_of_nonneg (show a-(1+adjustment)*w ≤0 by linarith) hy
    linarith
theorem unique (a ξ w adjustment y : ℝ) (hx : 0<ξ) (hy : 0≤y)
    (dominates : income a ξ w (q a ξ w adjustment)-adjustment*w*q a ξ w adjustment ≤
      income a ξ w y-adjustment*w*y) : y=q a ξ w adjustment := by
  by_contra ne
  have h := mul_pos hx (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))
  linarith [loss a ξ w adjustment y hx hy]
#print axioms unique
end
end ResponseLoss

namespace ResponseLoss
open Funding MeasureTheory
noncomputable section
variable {Ω Strategy : Type} [MeasurableSpace Ω]
-- Work on the procurement sigma field. Its marginal valuation measure is μ.
def purchaseSet (μ : Measure Ω) (M : Market Ω Strategy) (B : ℝ) (w y : Claim Ω) :=
  (∀ ω, 0≤y ω) ∧ Measurable y ∧ Integrable (w*y) μ ∧ ∀ ω, M.E 0 (w*y) ω ≤ B
theorem eliminateHedge (μ : Measure Ω) (M : Market Ω Strategy)
    (L1 : ∀ g, M.admissible g ↔ Integrable g μ)
    (B : ℝ) (w y : Claim Ω) (nw : ∀ ω, 0 ≤ w ω) (mw : Measurable w) :
    follower M B w y ↔ purchaseSet μ M B w y := by
  constructor
  · rintro ⟨ny,my,h⟩
    have pay : Integrable (w*y) μ := by
      obtain ⟨θ,tm,_,_,dom⟩ := h
      have cash := (L1 _).mp (M.add _ tm B)
      refine Integrable.mono' cash (mw.mul my).aestronglyMeasurable ?_
      filter_upwards with u
      rw [Real.norm_eq_abs,Pi.mul_apply,abs_of_nonneg (mul_nonneg (nw u) (ny u))]
      exact dom u
    exact ⟨ny,my,pay,(limitExactly _ _ ((L1 _).mpr pay) _).mp h⟩
  · rintro ⟨ny,my,pay,h⟩
    exact ⟨ny,my,(limitExactly _ _ ((L1 _).mpr pay) _).mpr h⟩
def attainable (μ : Measure Ω) (M : Market Ω Strategy) (B : ℝ) (w a : Claim Ω)
    (ξ : ℝ) (v : Claim Ω) :=
  ∃ y, purchaseSet μ M B w y ∧ M.E 0 (fun u => income (a u) ξ (w u) (y u))=v
theorem exactRetailBest (μ : Measure Ω) (M : Market Ω Strategy)
    (L1 : ∀ g, M.admissible g ↔ Integrable g μ)
    (B : ℝ) (w a : Claim Ω) (ξ : ℝ) (nw : ∀ ω, 0 ≤ w ω) (mw : Measurable w) (y : Claim Ω) :
    retailer M B w a ξ y ↔ purchaseSet μ M B w y ∧
      IsGreatest {v | attainable μ M B w a ξ v}
        (M.E 0 (fun u => income (a u) ξ (w u) (y u))) := by
  have e (z : Claim Ω) := eliminateHedge μ M L1 B w z nw mw
  constructor
  · rintro ⟨h,b⟩
    refine ⟨(e _).mp h,⟨y,(e _).mp h,rfl⟩,?_⟩
    rintro v ⟨z,hz,rfl⟩
    exact b z ((e z).mpr hz)
  · rintro ⟨h,_,g⟩
    exact ⟨(e _).mpr h,fun z hz => g ⟨z,(e z).mp hz,rfl⟩⟩
theorem zeroDate (M : Market Ω Strategy) (B : ℝ) (w y : Claim Ω)
    (pay : M.admissible (w*y)) (date : M.τ=0) :
    financed M (w*y) B ↔ ∀ ω, w ω*y ω ≤ B := by
  have e := M.endTime _ pay
  rw [date] at e
  rw [limitExactly _ _ pay,e]
  rfl
#print axioms eliminateHedge
#print axioms exactRetailBest
#print axioms zeroDate
end
end ResponseLoss


namespace Funding
open WholeReference Contract
noncomputable section
variable {p : GParam}
-- Do not assume existence of a maximiser, or average over initial information.
-- The order is the pointwise order on all time-zero event integrals.
theorem leaderOptima (d : GInput p) (hd : validInput d)
    (w : Plan p) (v : Value p) :
    ((gold p).feasible d w ∧ (gold p).value d w = v ∧
      ∀ z, (gold p).feasible d z → (gold p).value d z ≤ v) ↔
    ∃ x : Plan p, (original p).feasible d x ∧ clean x = w ∧
      (submitted p).value d x = v ∧
      ∀ z, (original p).feasible d z → (submitted p).value d z ≤ v := by
  constructor
  · rintro ⟨hw,ev,b⟩
    obtain ⟨x,hx,e,f⟩ := (producer d hd w v).mp ⟨hw,ev⟩
    refine ⟨x,hx,e,f,?_⟩
    intro z hz
    obtain ⟨ok,eq⟩ := (producer d hd (clean z) ((submitted p).value d z)).mpr ⟨z,hz,rfl,rfl⟩
    exact eq.symm.trans_le (b _ ok)
  · rintro ⟨x,hx,e,f,b⟩
    obtain ⟨ok,eq⟩ := (producer d hd w v).mpr ⟨x,hx,e,f⟩
    refine ⟨ok,eq,?_⟩
    intro z hz
    obtain ⟨u,hu,_,e'⟩ := (producer d hd z ((gold p).value d z)).mp ⟨hz,rfl⟩
    exact e'.symm.trans_le (b _ hu)
theorem upperProfits (d : GInput p) (hd : validInput d) (v : Value p) :
    (∀ z, (gold p).feasible d z → (gold p).value d z ≤ v) ↔
    (∀ z, (original p).feasible d z → (submitted p).value d z ≤ v) := by
  constructor
  · intro h z hz
    have a := (producer d hd (clean z) ((submitted p).value d z)).mpr ⟨z,hz,rfl,rfl⟩
    exact a.2.symm.trans_le (h _ a.1)
  · intro h z hz
    obtain ⟨u,hu,_,e⟩ := (producer d hd z ((gold p).value d z)).mp ⟨hz,rfl⟩
    exact e.symm.trans_le (h _ hu)
#print axioms leaderOptima
#print axioms upperProfits
end
end Funding
namespace Hedge
noncomputable section
-- Price and cost at each node from unnormalised branch masses. The two
-- residual outcomes at a leaf contribute the same wholesale payment.
def exactClaim : Tree → ℝ → Prop
  | .leaf _ w y, v => v=w*y
  | .node x _ l r, v => ∃ C θ : ℝ, C+θ*x=v ∧ exactClaim l (C+θ*price l) ∧
      exactClaim r (C+θ*price r)
theorem replicateEveryLeaf (t : Tree) (hf : fair t) (v : ℝ) :
    exactClaim t v ↔ v=cost t := by
  induction t generalizing v with
  | leaf => exact Iff.rfl
  | node x p l r L R =>
    obtain ⟨_,_,_,ne,quote,hl,hr⟩ := hf
    rw [exactClaim,cost]
    constructor
    · rintro ⟨C,θ,rfl,h1,h2⟩
      rw [← (L hl _).mp h1,← (R hr _).mp h2,quote]
      ring
    · rintro rfl
      let θ := (cost r-cost l)/(price r-price l)
      have e : θ*(price r-price l)=cost r-cost l := div_mul_cancel₀ _ (sub_ne_zero.mpr ne.symm)
      refine ⟨cost l-θ*price l,θ,?_,(L hl _).mpr (by ring),(R hr _).mpr ?_⟩
      · rw [quote]; linarith [congrArg (fun z => (1-p)*z) e]
      · linarith
#print axioms replicateEveryLeaf
end
end Hedge
