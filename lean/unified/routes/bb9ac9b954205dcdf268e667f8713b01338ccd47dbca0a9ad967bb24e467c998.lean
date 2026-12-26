import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence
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
-- import Mathlib.MeasureTheory.Integral.IntegralEqImproper
-- import Mathlib.MeasureTheory.Integral.DominatedConvergence
namespace Producer
open WholeReference MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal
def phi (x : ℝ) := Real.exp (-(x*x/2))/Real.sqrt (2*Real.pi)
def cdf (z : ℝ) := ∫ x in Iic z, phi x
def law := gaussianReal 0 1
theorem std : phi = gaussianPDFReal 0 1 := by
  funext x
  simp [phi, gaussianPDFReal,div_eq_mul_inv]
  ring_nf
theorem integrable : Integrable phi := by rw [std];exact integrable_gaussianPDFReal _ _
theorem nn (x : ℝ) : 0 ≤ phi x := by unfold phi; positivity
theorem standardCDF (z : ℝ) : cdf z = (law (Iic z)).toReal := by
  unfold cdf law
  rw [std,gaussianReal_apply_eq_integral _ one_ne_zero, ENNReal.toReal_ofReal]
  exact integral_nonneg (gaussianPDFReal_nonneg _ _)
theorem normalized : (∫ x,phi x) = 1 := by
  have e := gaussianReal_apply_eq_integral 0 one_ne_zero Set.univ
  rw [measure_univ,Measure.restrict_univ] at e
  rw [std,← ENNReal.ofReal_eq_one]
  exact e.symm
theorem whole (b : ℝ) : (∫ x, if x ≤ b then phi x else 0) = cdf b := by
  simpa [Set.indicator,cdf] using (integral_indicator (μ:=volume) (f:=phi) (measurableSet_Iic (a:=b)))
theorem tail {f : ℝ → ℝ} (h : ∀ a, IntegrableOn f (Iic a)) :
    Tendsto (fun t => ∫ y in Iic t,f y) atBot (𝓝 0) := by
  have v := intervalIntegral_tendsto_integral_Iic (0:ℝ) (h 0) (show Tendsto (fun x : ℝ => x) atBot atBot from tendsto_id)
  simpa only [id_eq,← intervalIntegral.integral_Iic_sub_Iic (h _) (h 0),sub_sub_cancel,sub_self]
    using (tendsto_const_nhds (x:=∫ y in Iic 0,f y)).sub v

theorem liftCDF (b : ℝ) : cdf b = cdf 0 + ∫ y in (0:ℝ)..b,phi y := by
  rw [← intervalIntegral.integral_Iic_sub_Iic integrable.integrableOn integrable.integrableOn]
  unfold cdf; ring
theorem cont : Continuous cdf := by
  rw [show cdf = (fun b => cdf 0 + ∫ y in (0:ℝ)..b,phi y) from funext liftCDF]
  exact continuous_const.add (integrable.continuous_primitive 0)
theorem strict : StrictMono cdf := by
  intro a b hab
  rw [← sub_pos,cdf,cdf,intervalIntegral.integral_Iic_sub_Iic integrable.integrableOn integrable.integrableOn]
  exact intervalIntegral.intervalIntegral_pos_of_pos integrable.intervalIntegrable
    (fun _ => by unfold phi; positivity) hab

variable {d : ContractData}
def fraction (d : ContractData) := (d.emergency-d.unitCost)/(d.emergency-d.salvage)
theorem existsQuantile (hd : (gold ()).accepts d) : ∃ y, cdf y = fraction d := by
  have b := hd.2.2.1
  have c := hd.2.2.2.1
  have q := sub_pos.mpr (b.trans c)
  have h : 0 < fraction d := div_pos (sub_pos.mpr c) q
  have k : fraction d < 1 := (div_lt_one q).mpr (by linarith)
  have left : Tendsto cdf atBot (𝓝 0) := tail (fun _ => integrable.integrableOn)
  have right : Tendsto cdf atTop (𝓝 1) := by
    have v := intervalIntegral_tendsto_integral_Ioi (0:ℝ) integrable.integrableOn
      (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id)
    have lim := (tendsto_const_nhds (x:=cdf 0)).add v
    rw [← normalized,← intervalIntegral.integral_Iic_add_Ioi
      (b:=0) integrable.integrableOn integrable.integrableOn]
    exact lim.congr (fun t => (liftCDF t).symm)
  obtain ⟨l,hl⟩ := (left.eventually (gt_mem_nhds h)).exists
  obtain ⟨r,hr⟩ := (right.eventually (lt_mem_nhds k)).exists
  have le := strict.le_iff_le.mp (hl.le.trans hr.le)
  obtain ⟨y,_,e⟩ := intermediate_value_Icc le cont.continuousOn ⟨hl.le,hr.le⟩
  exact ⟨y,e⟩
theorem fractile {y : ℝ} (h : cdf y = fraction d) : criticalFractile d = y := by
  have same : {q : ℝ | fraction d ≤ (law (Iic q)).toReal} = Ici y := by
    ext z
    rw [mem_setOf_eq,← standardCDF,← h,mem_Ici,strict.le_iff_le]
  change sInf {q : ℝ | fraction d ≤ (law (Iic q)).toReal} = _
  rw [same,csInf_Ici]
def pdf (x : ℝ) : ℝ≥0 := ⟨phi x,nn x⟩
theorem pdfM : Measurable pdf := by
  exact Measurable.subtype_mk ((show Measurable phi by rw [std]; exact measurable_gaussianPDFReal _ _))
theorem byPdf : law = volume.withDensity (fun x => (pdf x:ℝ≥0∞)) := by
  unfold law
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero]
  congr 1
  funext x
  unfold gaussianPDF
  rw [← std,← ENNReal.ofReal_coe_nnreal]
  rfl
theorem stdInt (f : ℝ → ℝ) : (∫ x,f x ∂law) = ∫ x,f x * phi x := by
  rw [byPdf, integral_withDensity_eq_integral_smul pdfM]
  apply integral_congr_ae
  exact ae_of_all _ fun x => show phi x * f x = f x * phi x from mul_comm _ _
theorem finiteX : Integrable (fun x : ℝ => x) law := by
  rw [byPdf,integrable_withDensity_iff_integrable_smul pdfM]
  change Integrable (fun x => phi x*x) volume
  have a := (integrable_mul_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/2)).div_const (Real.sqrt (2*Real.pi))
  convert a using 1
  funext x
  unfold phi
  ring_nf

def var (d : ContractData) (s : ℝ) := d.priorVariance*(1-s*s)
def trans (d : ContractData) (s z : ℝ) := d.mean + Real.sqrt (var d s)*z
theorem push (d : ContractData) (s : ℝ) : posterior d s = law.map (trans d s) := by
  change _ = law.map ((d.mean+·) ∘ (Real.sqrt (var d s)*·))
  unfold law posterior
  rw [← Measure.map_map (measurable_const.add measurable_id') (measurable_const.mul measurable_id'),
    gaussianReal_map_const_mul,gaussianReal_map_const_add,mul_zero,zero_add,mul_one]
  congr 1
  ext
  rw [pow_two s]
  change ((var d s).toNNReal:ℝ) = (Real.sqrt (var d s))^2
  rw [Real.sqrt,← NNReal.coe_pow,NNReal.sq_sqrt]
def avg (d : ContractData) (s : ℝ) (f : ℝ → ℝ) :=
  if var d s = 0 then f d.mean else ∫ x, f (trans d s x) * phi x
theorem avgEq (d : ContractData) (s : ℝ) {f : ℝ → ℝ} (h : Measurable f) :
    avg d s f = ∫ x, f x ∂posterior d s := by
  unfold avg
  split
  · next z =>
    unfold posterior
    rw [pow_two,show d.priorVariance*(1-s*s) = 0 from z]
    simp
  · rw [push,integral_map _ h.aestronglyMeasurable, stdInt]
    exact (measurable_const.add (measurable_const.mul measurable_id)).aemeasurable
theorem finPost (d : ContractData) (s : ℝ) : Integrable (fun x : ℝ => x) (posterior d s) := by
  have h : Measurable (trans d s) := measurable_const.add (measurable_const.mul measurable_id)
  rw [push,integrable_map_measure measurable_id'.aestronglyMeasurable h.aemeasurable]
  letI : IsProbabilityMeasure law := by unfold law; infer_instance
  exact (integrable_const _).add (finiteX.const_mul _)
def mark (d : ContractData) (s : ℝ) (f : ℝ → ℝ) := 0 < avg d s (fun z => 1+|f z|)
theorem marker (d : ContractData) (s : ℝ) {f : ℝ → ℝ} (h : Measurable f) :
    mark d s f ↔ Integrable f (posterior d s) := by
  letI : IsProbabilityMeasure (posterior d s) := by unfold posterior; infer_instance
  unfold mark
  rw [avgEq d s (f:=fun z => 1+|f z|) (measurable_const.add (continuous_abs.measurable.comp h))]
  have one : Integrable (fun _ => (1:ℝ)) (posterior d s) := integrable_const _
  constructor
  · intro g
    have k : Integrable (fun z => 1+|f z|) (posterior d s) := by
      by_contra n
      rw [integral_undef n] at g
      exact g.false
    exact k.mono' h.aestronglyMeasurable (ae_of_all _ (fun z => by simp [Real.norm_eq_abs]))
  · intro k
    rw [integral_add one k.abs,integral_const,measure_univ,show (1:ℝ≥0∞).toReal = 1 by simp,one_smul]
    exact add_pos_of_pos_of_nonneg one_pos (integral_nonneg (fun _ => abs_nonneg _))
def pay (m : Menu) (a b : ℝ) := a*m.commission b+m.commission b*m.commission b/2+m.transfer b
theorem payEq (m : Menu) : pay m = sellerPay m := by
  funext a b; unfold pay sellerPay; ring
def U (m : Menu) := fun z => pay m z z
def W (m : Menu) := fun z => m.commission z*m.commission z
theorem monotonic (m : Menu) (a : ∀ z, 0 ≤ m.commission z) (h : ∀ z t,pay m z t ≤ pay m z z) :
    Monotone m.commission ∧ Monotone (U m) := by
  constructor
  · intro x y hxy
    rcases hxy.eq_or_lt with e|e
    · rw [e]
    by_contra! h1
    have p := mul_pos (sub_pos.mpr e) (sub_pos.mpr h1)
    have r := h x y
    have t := h y x
    unfold pay at r t
    linarith
  · intro x y hxy
    have t := h y x
    unfold U pay
    unfold pay at t
    linarith [mul_le_mul_of_nonneg_right hxy (a x)]
theorem costEq (d : ContractData) (s : ℝ) (m : Menu) :
    Integrable (W m) (posterior d s) ↔ Integrable (fun z => (m.commission z)^2/2) (posterior d s) := by
  simp only [pow_two]
  constructor
  · exact fun h => h.div_const _
  · intro h
    have v := h.mul_const 2
    simpa [W] using v
theorem join (d : ContractData) (s : ℝ) (m : Menu) (hm : Measurable m.commission)
    (h : Integrable (W m) (posterior d s)) : Integrable (fun z => z+m.commission z) (posterior d s) := by
  letI : IsProbabilityMeasure (posterior d s) := by unfold posterior; infer_instance
  apply (finPost d s).add
  have one : Integrable (fun _ => (1:ℝ)) (posterior d s) := integrable_const _
  apply (one.add h).mono' hm.aestronglyMeasurable
  apply ae_of_all
  intro z
  rw [Real.norm_eq_abs]
  change |m.commission z| ≤ 1 + m.commission z*m.commission z
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (m.commission z - 1),sq_nonneg (m.commission z + 1)]
def earnings (d : ContractData) (m : Menu) (s : ℝ) := avg d s (U m)-d.infoCost s
theorem eqE (d : ContractData) {m : Menu} (h : Measurable (U m)) :
    earnings d m = payoff d m := by
  funext s
  rw [earnings,avgEq _ _ h]
  simp only [U,payEq,payoff]

theorem same (d : ContractData) (m : Menu) (s y : ℝ) :
    (submitted ()).feasible d (m,s,y) ↔ (gold ()).feasible d ⟨m,s⟩ ∧ cdf y = fraction d := by
  change ((∀ z, 0 ≤ m.commission z) ∧ (∀ z t,pay m z t ≤ pay m z z) ∧
    ((∀ t ∈ domain,mark d t (U m)) ∧ mark d s (W m)) ∧
    (s ∈ domain ∧ ∀ t ∈ domain,earnings d m t ≤ earnings d m s) ∧
    0 ≤ earnings d m s ∧ (∫ z, if z ≤ y then phi z else 0) = fraction d) ↔ _
  rw [whole]
  constructor
  · rintro ⟨a,b,⟨h,j⟩,⟨t,response⟩,nonneg,q⟩
    obtain ⟨g,f⟩ := monotonic m a b
    have w := (marker d s (g.measurable.mul g.measurable)).mp j
    rw [eqE d f.measurable] at nonneg response
    rw [payEq] at b
    refine ⟨⟨t,a,b,?_,nonneg,join d s m g.measurable w,(costEq d s m).mp w⟩,q⟩
    intro r hr
    have k := (marker d r f.measurable).mp (h r hr)
    exact ⟨by unfold U at k; rw [payEq] at k; exact k,response r hr⟩
  · rintro ⟨⟨t,a,b,h,nonneg,_,w⟩,q⟩
    have b' : ∀ z t,pay m z t ≤ pay m z z := by rw [payEq]; exact b
    obtain ⟨g,f⟩ := monotonic m a b'
    rw [eqE d f.measurable]
    refine ⟨a,b',⟨?_,(marker d s (g.measurable.mul g.measurable)).mpr ((costEq d s m).mpr w)⟩,
      ⟨t,fun r hr => (h r hr).2⟩,nonneg,q⟩
    intro r hr
    apply (marker d r f.measurable).mpr
    unfold U; rw [payEq];exact (h r hr).1

theorem profit (d : ContractData) (m : Menu) (s y : ℝ)
    (h : (gold ()).feasible d ⟨m,s⟩) (q : cdf y = fraction d) :
    (submitted ()).value d (m,s,y) = (gold ()).value d ⟨m,s⟩ := by
  change avg d s (fun z => z+m.commission z) - avg d s (fun z => m.commission z*m.commission z/2)
    -d.infoCost s - (d.emergency-d.salvage)*phi y*Real.sqrt (d.noiseVariance+d.priorVariance*(s*s))
    - earnings d m s = _
  have b' : ∀ z t,pay m z t ≤ pay m z z := by rw [payEq];exact h.2.2.1
  obtain ⟨g,f⟩ := monotonic m h.2.1 b'
  have a := g.measurable
  rw [avgEq _ _ (measurable_id'.add a),avgEq _ _ ((a.mul a).div_const 2),eqE d f.measurable]
  simp only [gold,model,mismatch,fractile q,std,pow_two,add_comm d.noiseVariance]
end Producer
open Producer
theorem effective : PlanGraph.Equivalent (gold ()) (submitted ()) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · rintro d hd ⟨m,s⟩ h
    obtain ⟨y,q⟩ := existsQuantile hd
    exact ⟨(m,s,y),(same d m s y).mpr ⟨h,q⟩,rfl,profit d m s y h q⟩
  · rintro d _ ⟨m,s,y⟩ h
    obtain ⟨h',q⟩ := (same d m s y).mp h
    exact ⟨⟨m,s⟩,h',rfl,(profit d m s y h' q).symm⟩
end
#print axioms Producer.fractile
#print axioms Producer.avgEq
#print axioms Producer.marker
#print axioms Producer.monotonic
#print axioms Producer.join
#print axioms Producer.same
#print axioms Producer.profit
#print axioms effective


theorem R13exact : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by intro p; cases p; exact effective
#print axioms R13exact
#check R13exact
#check Producer.fractile
#check Producer.avgEq
#check Producer.marker
#check Producer.monotonic
#check Producer.join
#check Producer.same
#check Producer.profit
#check effective
