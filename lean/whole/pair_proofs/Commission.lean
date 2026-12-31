import Submission
import PlanGraph
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic
namespace Commission
open WholeReference PlanGraph Classical MeasureTheory Set
open scoped ENNReal Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 7000
set_option linter.unusedVariables false
theorem densityInt : Integrable density := by
  have eq : density = fun z : ℝ => Real.exp (-(1/2:ℝ)*z^2)/Real.sqrt (2*Real.pi) := by
    funext z
    unfold density
    ring_nf
  rw [eq]
  exact (integrable_exp_neg_mul_sq (b:=1/2) (by norm_num)).div_const _

theorem densityOne : (∫ z, density z) = 1 := by
  have eq : density = fun z : ℝ => Real.exp (-(1/2:ℝ)*z^2)/Real.sqrt (2*Real.pi) := by
    funext z
    unfold density
    ring_nf
  rw [eq,integral_div,integral_gaussian,show Real.pi/(1/2) = 2*Real.pi by ring]
  exact div_self (by positivity)

theorem pos (z : ℝ) : 0 ≤ density z := by unfold density; positivity

theorem cdfOne (z : ℝ) : cdf z ≤ 1 := by
  rw [← densityOne]
  exact setIntegral_le_integral densityInt (Filter.eventually_of_forall pos)

theorem cdfInc : Monotone cdf := by
  intro x y h
  exact setIntegral_mono_set densityInt.integrableOn (Filter.eventually_of_forall pos)
      (Filter.eventually_of_forall (fun _ a => le_trans a h))

theorem rescale (s : Set ℝ) (k : ℝ) (hk : 0 < k) :
    sInf {x : ℝ | x*k ∈ s} = sInf s / k := by
  by_cases he : s.Nonempty
  · let t := {x : ℝ | x*k ∈ s}
    have te : t.Nonempty := by
      obtain ⟨x,h⟩ := he
      exact ⟨x/k,by simpa [t,hk.ne'] using h⟩
    by_cases hb : BddBelow s
    · have lb : sInf s / k ∈ lowerBounds t :=
        fun x hx => (div_le_iff hk).mpr (csInf_le hb hx)
      refine le_antisymm ((le_div_iff hk).mpr (le_csInf he ?_)) (le_csInf te lb)
      intro x hx
      apply (le_div_iff hk).mp
      apply csInf_le (show BddBelow t from ⟨_,lb⟩)
      simpa [t,hk.ne'] using hx
    · have ht : ¬BddBelow t := by
        rintro ⟨l,hl⟩
        refine hb ⟨l*k,?_⟩
        intro x hx
        apply (le_div_iff hk).mp
        exact hl (show x/k ∈ t from by simpa [t,hk.ne'] using hx)
      rw [Real.sInf_of_not_bddBelow ht,Real.sInf_of_not_bddBelow hb,zero_div]
  · rw [Set.not_nonempty_iff_eq_empty.mp he]
    simp

theorem finitePlus (g : ℝ → ℝ) (hg : Integrable g) :
    SignedIntegral.pos volume g ≠ ⊤ := by
  apply ne_of_lt
  exact lt_of_le_of_lt (lintegral_mono (fun z => ENNReal.ofReal_le_ofReal (le_abs_self (g z) |>.trans (Real.norm_eq_abs _).symm.le)))
    ((hasFiniteIntegral_iff_norm g).mp hg.hasFiniteIntegral)

theorem finiteBoth (f : ℝ → ℝ) (m : AEStronglyMeasurable f volume)
    (hp : SignedIntegral.pos volume f ≠ ⊤) (hn : SignedIntegral.neg volume f ≠ ⊤) :
    Integrable f := by
  refine ⟨m,(hasFiniteIntegral_iff_norm f).mpr ?_⟩
  have hm : AEMeasurable (fun z => ENNReal.ofReal (f z)) volume :=
    m.aemeasurable.ennreal_ofReal
  have e (z : ℝ) : ENNReal.ofReal ‖f z‖ =
      ENNReal.ofReal (f z) + ENNReal.ofReal (-f z) := by
    rw [Real.norm_eq_abs]
    rcases le_total 0 (f z) with h|h
    · rw [abs_of_nonneg h,ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h),add_zero]
    · rw [abs_of_nonpos h,ENNReal.ofReal_of_nonpos h,zero_add]
  simp_rw [e]
  rw [lintegral_add_left' hm]
  exact ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hp,lt_top_iff_ne_top.mpr hn⟩

theorem signed (f : ℝ → ℝ) (m : AEStronglyMeasurable f volume)
    (hp : SignedIntegral.pos volume f ≠ ⊤) (a : ℝ) :
    (if Integrable f then ((a + ∫ y, f y : ℝ) : EReal) else -(⊤:EReal)) =
       (a:EReal) + SignedIntegral.integral volume f := by
  have coe (x : ℝ≥0∞) (h : x ≠ ⊤) : (x.toReal:EReal) = (x:EReal) := by
    rw [← EReal.toReal_coe_ennreal]
    exact EReal.coe_toReal (mt EReal.coe_ennreal_eq_top_iff.mp h) (EReal.coe_ennreal_ne_bot _)
  split
  · rename_i hi
    have hn : SignedIntegral.neg volume f ≠ ⊤ := finitePlus _ hi.neg
    rw [EReal.coe_add,integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi,EReal.coe_sub]
    unfold SignedIntegral.pos at hp
    unfold SignedIntegral.neg at hn
    rw [coe _ hp,coe _ hn]
    rfl
  · rename_i hn
    have inf : SignedIntegral.neg volume f = ⊤ := by
      by_contra h
      exact hn (finiteBoth f m hp h)
    rw [SignedIntegral.integral,SignedIntegral.difference,inf,EReal.coe_ennreal_top,EReal.sub_top,EReal.add_bot]
    rfl

theorem globalMeasure (x : Menu) (h : ∀ t, IntegrableOn x.commission (Iic t)) :
    AEStronglyMeasurable x.commission volume := by
  have he : (⋃ n : ℕ, Iic (n:ℝ)) = univ := by
    ext u
    simp only [mem_iUnion,mem_Iic,mem_univ,iff_true]
    exact exists_nat_ge u
  have t := (aestronglyMeasurable_iUnion_iff (μ:=volume) (f:=x.commission)
    (s:=fun n : ℕ => Iic (n:ℝ))).mpr (fun n => (h n).aestronglyMeasurable)
  rwa [he,Measure.restrict_univ] at t

theorem incomeMeas (d : Data) (x : Menu) (h : ∀ t, IntegrableOn x.commission (Iic t)) :
    AEStronglyMeasurable (earningsDensity d x) volume := by
  have m := globalMeasure x h
  have st : Measurable (standardized d) := by unfold standardized; fun_prop
  have pr : Measurable density := by unfold density; fun_prop
  have cum := (cdfInc.measurable.comp st).aestronglyMeasurable (μ:=volume)
  have den := (pr.comp st).aestronglyMeasurable (μ:=volume)
  unfold earningsDensity
  dsimp only
  exact (((aestronglyMeasurable_const.mul m).sub (aestronglyMeasurable_const.mul (m.pow 2))).mul
    aestronglyMeasurable_const |>.mul den).sub
    ((aestronglyMeasurable_const.mul (aestronglyMeasurable_const.sub cum)).mul m)

variable {p : Parameter} {d : Data}
theorem factor (h : (model p).accepts d) :
  Real.sqrt (marketPrecision d * signalPrecision d / totalPrecision d) =
    1 / Real.sqrt (d.marketVariance + d.signalVariance) := by
  have a := h.2.2.2.1
  have b := h.2.2.2.2.1
  rw [← Real.sqrt_one,← Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1)]
  congr 1
  unfold totalPrecision marketPrecision signalPrecision
  field_simp
  ring

theorem finite (h : (model p).accepts d) (x : Menu) (nn : ∀ y, 0 ≤ x.commission y) :
    SignedIntegral.pos volume (earningsDensity d x) ≠ ⊤ := by
  have a := h.2.2.2.1
  have b := h.2.2.2.2.1
  have c := h.2.2.2.2.2
  have st : Integrable (fun y => density (standardized d y)) volume :=
    (densityInt.comp_div (R:=Real.sqrt (d.marketVariance + d.signalVariance)) (by positivity)).comp_sub_right d.marketMean
  let K := d.efficiency / 2 * (d.wholesale - d.cost)^2
  let u := Real.sqrt (marketPrecision d*signalPrecision d/totalPrecision d)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hm : Integrable (fun y => K*u*density (standardized d y)) volume := st.const_mul _
  apply ne_of_lt
  refine lt_of_le_of_lt ?_ (lt_top_iff_ne_top.mpr (finitePlus _ hm))
  unfold SignedIntegral.pos
  apply lintegral_mono
  intro y
  apply ENNReal.ofReal_le_ofReal
  have l : 0 ≤ share d := by
    unfold share totalPrecision marketPrecision signalPrecision
    positivity
  have z := mul_nonneg (mul_nonneg l (sub_nonneg.mpr (cdfOne (standardized d y)))) (nn y)
  unfold earningsDensity
  dsimp only
  apply le_trans (sub_le_self _ z)
  apply mul_le_mul_of_nonneg_right _ (pos _)
  apply mul_le_mul_of_nonneg_right _ hu
  dsimp only [K]
  nlinarith only [mul_nonneg c.le (sq_nonneg (x.commission y - (d.wholesale - d.cost)))]

theorem indicator (f : ℝ → ℝ) (y : ℝ) :
    (∫ v : ℝ, if v ≤ y then f v else 0) = ∫ v in Iic y, f v := by
  rw [← integral_indicator measurableSet_Iic]
  rfl

theorem feasible (h : (model p).accepts d) (x : Menu) :
    (submitted p).feasible d x ↔ (model p).feasible d x := by
  have e (y : ℝ) : Integrable (fun s => if s ≤ y then x.commission s else 0) volume ↔
      IntegrableOn x.commission (Iic y) volume :=
    integrable_indicator_iff (μ:=volume) (s:=Iic y) (f:=x.commission) measurableSet_Iic
  dsimp only [submitted,model]
  simp only [e,indicator x.commission]
  constructor
  · rintro ⟨n,m,w⟩
    exact ⟨fun y => ⟨n y,w y,m y⟩,finite h x n⟩
  · rintro ⟨a,_⟩
    exact ⟨fun y => (a y).1,fun y => (a y).2.2,fun y => (a y).2.1⟩

def rawPDF (z : ℝ) := Real.exp (-(z^2/2)) / Real.sqrt (2*Real.pi)
theorem pdf : rawPDF = density := by
  funext z
  simp only [rawPDF,density,neg_div]
def rawCDF (z : ℝ) := ∫ y, if y ≤ z then rawPDF y else 0
def quant (d : Data) := sInf {z | rawCDF z ≥ (d.retail-d.wholesale)/d.retail} / Real.sqrt (totalPrecision d)
def rawIncome (d : Data) (x : Menu) (y : ℝ) :=
  let a := x.commission y
  let k := d.efficiency
  let z := standardized d y
  (k*(d.wholesale-d.cost)*a - (k/2)*a^2) *
    (rawPDF z / Real.sqrt (d.marketVariance + d.signalVariance)) -
    share d*(1-rawCDF z)*a

theorem dist : rawCDF = cdf := by
  unfold rawCDF
  rw [pdf]
  exact funext fun y => indicator density y

theorem price (h : (model p).accepts d) :
    quant d = orderQuantile d := by
  have a := h.2.2.2.1
  have b := h.2.2.2.2.1
  have t : 0 < Real.sqrt (totalPrecision d) := by
    unfold totalPrecision marketPrecision signalPrecision
    positivity
  unfold quant
  rw [dist]
  exact (rescale {z | cdf z ≥ (d.retail-d.wholesale)/d.retail} _ t).symm

theorem exactIncome (h : (model p).accepts d) (x : Menu) :
    rawIncome d x = earningsDensity d x := by
  funext y
  unfold rawIncome earningsDensity
  dsimp only
  rw [pdf,dist,factor h]
  ring

theorem value (h : (model p).accepts d) (x : Menu) (hx : (model p).feasible d x) :
    (submitted p).value d x = (model p).value d x := by
  change (if Integrable (rawIncome d x) volume then
      (((d.wholesale-d.cost)*(quant d+d.marketMean)-x.constant + ∫ y,rawIncome d x y : ℝ) : EReal)
      else -(⊤:EReal)) = _
  rw [exactIncome h,price h,signed _ (incomeMeas d x (fun z => (hx.1 z).2.2)) hx.2]
  rw [show (d.wholesale-d.cost)*(orderQuantile d+d.marketMean)-x.constant = -x.constant+(d.wholesale-d.cost)*(orderQuantile d+d.marketMean) by ring]
  rfl

theorem equivalent : ∀ p, Equivalent (WholeReference.model p) (submitted p) := by
  intro p
  refine equivalentOfTransfers rfl ?_ ?_
  · intro d hd x hx
    exact ⟨x,(feasible hd x).mpr hx,rfl,value hd x hx⟩
  · intro d hd x hx
    have hy := (feasible hd x).mp hx
    exact ⟨x,hy,rfl,(value hd x hy).symm⟩
end
end Commission
#print axioms Commission.densityOne
#print axioms Commission.cdfOne
#print axioms Commission.rescale
#print axioms Commission.signed
#print axioms Commission.globalMeasure
#print axioms Commission.incomeMeas
#print axioms Commission.finite
#print axioms Commission.feasible
#print axioms Commission.price
#print axioms Commission.exactIncome
#print axioms Commission.value
#print axioms Commission.equivalent
