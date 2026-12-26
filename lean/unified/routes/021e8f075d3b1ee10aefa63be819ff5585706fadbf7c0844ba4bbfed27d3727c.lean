import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.SetIntegral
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

theorem effective (p : GParam) : PlanGraph.Equivalent (gold p) (original p) := by
  apply PlanGraph.equivalentOfTransfers (a:=gold p) (b:=original p) rfl
  · intro d hd x h
    obtain ⟨fe,eq⟩ := (exchange p d hd x).1 h
    exact ⟨x,⟨fe,necessary d hd x h⟩,eq,value d hd x⟩
  · intro d hd x h
    obtain ⟨hw,hu⟩ := enough d hd x h.1 h.2
    obtain ⟨fe,_,eq⟩ := finiteTransfer d hd x h.1 hw hu
    exact ⟨clean x,fe,rfl,eq⟩
end
#print axioms Contract.gen
#print axioms Contract.value
#print axioms Contract.finiteTransfer
#print axioms Contract.enough
#print axioms Contract.necessary
#print axioms exchange
#print axioms effective

#check effective

#check Contract.gen
#check Contract.value
#check Contract.finiteTransfer
#check Contract.enough
#check Contract.necessary
#check exchange
#check effective
