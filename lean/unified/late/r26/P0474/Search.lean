import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import CheckSubmission
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open MeasureTheory WholeReference
noncomputable section
namespace MenuAudit
-- A finite point spike of arbitrary magnitude. It can induce negative
-- wages while leaving all integrals unchanged. Participation is pointwise.
def spike (s : ℝ) : Menu := ⟨fun t => if t = 0 then s else 0, 0⟩
theorem vanishes (s : ℝ) : (spike s).commission =ᵐ[volume] fun _ => (0:ℝ) := by
  filter_upwards [show ∀ᵐ y : ℝ ∂volume, y ≠ 0 from by simp [ae_iff]] with y hy
  simp [spike,hy]
theorem positivePart (d : Data) (s : ℝ) :
    SignedIntegral.pos volume (earningsDensity d (spike s)) = 0 := by
  unfold SignedIntegral.pos
  calc
   _ = ∫⁻ _ : ℝ, (0:ENNReal) := by
     apply lintegral_congr_ae
     filter_upwards [vanishes s] with y hy
     simp [earningsDensity,hy]
   _ = 0 := by simp
theorem pointTest (p : Parameter) (d : Data) (s : ℝ) (hs : 0 ≤ s) :
    (model p).feasible d (spike s) ∧
    ∀ z, cdf z = (d.retail-d.wholesale)/d.retail →
      (submitted p).feasible d (spike s,z) := by
  have pos : ∀ y, 0 ≤ (spike s).commission y := by
    intro y
    by_cases e : y = 0 <;> simp [spike,e,hs]
  have integr (y : ℝ) : Integrable (spike s).commission (volume.restrict (Set.Iic y)) :=
    (integrable_zero _ _ _).congr (ae_restrict_of_ae (vanishes s).symm)
  have participation (y : ℝ) : 0 ≤ envelope d (spike s) y := by
    unfold envelope
    rw [integral_congr_ae (ae_restrict_of_ae (vanishes s))]
    simp [spike]
  have hp := (positivePart d s).trans_ne (by simp : (0:ENNReal) ≠ ⊤)
  refine ⟨⟨fun y => ⟨pos y,participation y,integr y⟩,hp⟩,?_⟩
  intro z hz
  rw [densityIdentity] at hp
  exact ⟨hz,fun y => ⟨pos y,integr y,participation y⟩,hp⟩
theorem negativeInfinity (p : Parameter) (d : Data) (x : Menu)
    (ok : (model p).feasible d x) (neg : SignedIntegral.neg volume (earningsDensity d x) = ⊤)
    (z : ℝ) :
    (model p).value d x = ⊥ ∧ (submitted p).value d (x,z) = ⊥ := by
  have pos : SignedIntegral.pos volume (earningsDensity d x) ≠ ⊤ := ok.2
  simp only [model,submitted,←densityIdentity]
  simp [SignedIntegral.integral,SignedIntegral.difference,neg,pos]
#print axioms pointTest
#print axioms negativeInfinity
end MenuAudit
end

-- Start of r23 mathematical audit
-- CDF and threshold lemmas adapted to this interface from the earlier Agents proof.
namespace R23Contract
open WholeReference MeasureTheory Set Filter
open scoped Topology
noncomputable section
theorem rewriteDensity : density = fun x : ℝ =>
    Real.exp (-(1/2:ℝ) * x^2) / Real.sqrt (2*Real.pi) := by
  funext x
  unfold density
  ring_nf
theorem integrable : Integrable density := by
  rw [rewriteDensity]
  exact (integrable_exp_neg_mul_sq (b:=1/2) (by norm_num)).div_const _
theorem normalized : (∫ y,density y) = 1 := by
  rw [rewriteDensity,integral_div,integral_gaussian]
  rw [show Real.pi/(1/2:ℝ)=2*Real.pi by ring,div_self]
  positivity
theorem whole (f : ℝ → ℝ) (b : ℝ) :
    (∫ x, if x≤b then f x else 0) = ∫ x in Iic b, f x := by
  simpa [Set.indicator] using (integral_indicator (μ:=volume) (f:=f) (measurableSet_Iic (a:=b)))
theorem tail {f : ℝ → ℝ} (h : ∀ a, IntegrableOn f (Iic a)) :
    Tendsto (fun t => ∫ y in Iic t,f y) atBot (𝓝 0) := by
  have v := intervalIntegral_tendsto_integral_Iic (0:ℝ) (h 0) (show Tendsto (fun x : ℝ => x) atBot atBot from tendsto_id)
  simpa only [id_eq,← intervalIntegral.integral_Iic_sub_Iic (h _) (h 0),sub_sub_cancel,sub_self]
    using (tendsto_const_nhds (x:=∫ y in Iic 0,f y)).sub v

theorem liftCDF (b : ℝ) : cdf b = cdf 0 + ∫ y in (0:ℝ)..b,density y := by
  rw [← intervalIntegral.integral_Iic_sub_Iic integrable.integrableOn integrable.integrableOn]
  unfold cdf; ring
theorem cont : Continuous cdf := by
  rw [show cdf = (fun b => cdf 0 + ∫ y in (0:ℝ)..b,density y) from funext liftCDF]
  exact continuous_const.add (integrable.continuous_primitive 0)
theorem strict : StrictMono cdf := by
  intro a b hab
  rw [← sub_pos,cdf,cdf,intervalIntegral.integral_Iic_sub_Iic integrable.integrableOn integrable.integrableOn]
  exact intervalIntegral.intervalIntegral_pos_of_pos integrable.intervalIntegrable
    (fun _ => by unfold density; positivity) hab

variable {d : Data}
def fraction (d : Data) := (d.retail-d.wholesale)/d.retail
theorem existsQuantile (hd : (model ()).accepts d) : ∃ y, cdf y = fraction d := by
  have a := hd.1
  have b := hd.2.1
  have c := hd.2.2.1
  have p := a.trans b
  have q := p.trans c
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
theorem threshold (hd : (model ()).accepts d) {y : ℝ} (hy : cdf y = fraction d) :
    orderQuantile d = y/Real.sqrt (totalPrecision d) := by
  have m := hd.2.2.2.1
  have s := hd.2.2.2.2.1
  have h : 0 < Real.sqrt (totalPrecision d) := by
    unfold totalPrecision marketPrecision signalPrecision; positivity
  have same : {q : ℝ | fraction d ≤ cdf (q*Real.sqrt (totalPrecision d))} =
      Ici (y/Real.sqrt (totalPrecision d)) := by
    ext x
    rw [mem_setOf_eq,← hy,mem_Ici,strict.le_iff_le,div_le_iff h]
  change sInf {q : ℝ | fraction d ≤ cdf (q*Real.sqrt (totalPrecision d))} = _
  rw [same,csInf_Ici]


def net (d : Data) (x : Menu) (z : ℝ) :=
  let a := x.commission z
  let y := standardized d z
  (d.efficiency*(d.wholesale-d.cost)*a-(d.efficiency/2)*(a*a)) *
    (density y/Real.sqrt (d.marketVariance+d.signalVariance)) -
      share d*(1-cdf y)*a
theorem netEq (hd : (model ()).accepts d) (x : Menu) : net d x = earningsDensity d x := by
  have a := hd.2.2.2.1
  have b := hd.2.2.2.2.1
  have q : marketPrecision d*signalPrecision d/totalPrecision d =
      1/(d.marketVariance+d.signalVariance) := by
    unfold totalPrecision marketPrecision signalPrecision
    have pos : 0 < 1/d.marketVariance + 1/d.signalVariance := by positivity
    field_simp
    ring
  funext z
  unfold net earningsDensity
  rw [q, Real.sqrt_div (by norm_num), Real.sqrt_one]
  ring


theorem allContracts (hd : (model ()).accepts d) (x : Menu) :
    ∃! z : ℝ, cdf z = fraction d ∧
      ((model ()).feasible d x ↔ (submitted ()).feasible d (x,z)) ∧
      (model ()).value d x = (submitted ()).value d (x,z) := by
  obtain ⟨z,hz⟩ := existsQuantile hd
  refine ⟨z,⟨hz,?_,sameProfit () d x z (threshold hd hz).symm⟩,?_⟩
  · simp only [model,submitted,← densityIdentity,envelope]
    constructor
    · rintro ⟨ha,hf⟩
      exact ⟨hz,fun y => ⟨(ha y).1,(ha y).2.2,(ha y).2.1⟩,hf⟩
    · rintro ⟨_,ha,hf⟩
      exact ⟨fun y => ⟨(ha y).1,(ha y).2.2,(ha y).2.1⟩,hf⟩
  · intro y hy
    exact strict.injective (hy.1.trans hz.symm)

theorem boundary (x : Menu) (h : (model ()).feasible d x) :
    Tendsto (envelope d x) atBot (𝓝 x.constant) ∧ 0 ≤ x.constant := by
  have lim := tail (f:=x.commission) (fun y => (h.1 y).2.2)
  have he : Tendsto (envelope d x) atBot (𝓝 x.constant) := by
    simpa [envelope] using (tendsto_const_nhds (x:=x.constant)).add
      ((tendsto_const_nhds (x:=share d)).mul lim)
  exact ⟨he,ge_of_tendsto he (eventually_of_forall (fun y => (h.1 y).2.1))⟩

def conditionalMean (d : Data) (y : ℝ) :=
  (marketPrecision d*d.marketMean + signalPrecision d*y)/totalPrecision d
def order (d : Data) (y effort : ℝ) := orderQuantile d + conditionalMean d y + effort
def wage (d : Data) (x : Menu) (y : ℝ) := envelope d x y -
  x.commission y*(orderQuantile d+conditionalMean d y+d.efficiency/2*x.commission y)
def payment (d : Data) (x : Menu) (y b : ℝ) := x.commission y*b + wage d x y
def agent (d : Data) (x : Menu) (y e : ℝ) :=
  payment d x y (order d y e) - e^2/(2*d.efficiency)
theorem effortGap (hd : (model ()).accepts d) (x : Menu) (y e : ℝ) :
    agent d x y e = envelope d x y - (e-d.efficiency*x.commission y)^2/(2*d.efficiency) ∧
    agent d x y (d.efficiency*x.commission y) = envelope d x y ∧
    agent d x y e ≤ envelope d x y := by
  have hk := hd.2.2.2.2.2
  have eq (r : ℝ) : agent d x y r = envelope d x y -
      (r-d.efficiency*x.commission y)^2/(2*d.efficiency) := by
    unfold agent payment order wage
    field_simp
    <;> ring
  exact ⟨eq e, by rw [eq]; simp, by rw [eq]; exact sub_le_self _ (by positivity)⟩
#print axioms strict
#print axioms threshold
#print axioms netEq
#print axioms allContracts
#print axioms boundary
#print axioms effortGap
end
end R23Contract

namespace Menu26
open WholeReference MeasureTheory Set Filter R23Contract
noncomputable section
variable {d : Data}
theorem tailNonneg (x : ℝ) : 0 ≤ 1-cdf x := by
  have h := intervalIntegral.integral_Iic_add_Ioi (b:=x)
    R23Contract.integrable.integrableOn R23Contract.integrable.integrableOn
  rw [normalized] at h
  have hn : 0 ≤ ∫ y in Ioi x, density y :=
    integral_nonneg (fun y => by unfold density; positivity)
  unfold cdf
  linarith

def ceilingFee (d : Data) (y : ℝ) :=
  (d.efficiency / 2 * (d.wholesale - d.cost)^2) *
   (density (standardized d y) / Real.sqrt (d.marketVariance + d.signalVariance))

theorem pointwise (hd : (model ()).accepts d) (x : Menu) (y : ℝ)
    (ha : 0 ≤ x.commission y) :
    earningsDensity d x y ≤ ceilingFee d y := by
  have hne := netEq hd x
  obtain ⟨_,_,_,hv,hu,hk⟩ := hd
  have hs : 0 ≤ share d := by
    unfold share totalPrecision marketPrecision signalPrecision
    positivity
  have hm : 0 ≤ density (standardized d y) / Real.sqrt (d.marketVariance+d.signalVariance) := by
    unfold density; positivity
  rw [← hne]
  unfold net ceilingFee
  dsimp only
  refine le_trans (sub_le_self _ (mul_nonneg (mul_nonneg hs (tailNonneg _)) ha)) ?_
  apply mul_le_mul_of_nonneg_right _ hm
  nlinarith [mul_nonneg hk.le (sq_nonneg (d.wholesale-d.cost-x.commission y))]

theorem envelopeIntegrable (hd : (model ()).accepts d) : Integrable (ceilingFee d) := by
  let V := d.marketVariance+d.signalVariance
  have hp : 0 < V := add_pos hd.2.2.2.1 hd.2.2.2.2.1
  have he (x : ℝ) :
      Real.exp (-((x-d.marketMean)/Real.sqrt V)^2/2) ≤
      Real.exp (d.marketMean^2/(2*V)) * Real.exp (-(1/(4*V))*x^2) := by
    rw [← Real.exp_add,Real.exp_le_exp,div_pow,Real.sq_sqrt hp.le]
    rw [show -((x-d.marketMean)^2/V)/2 = (-2*(x-d.marketMean)^2)/(4*V) by field_simp <;> ring,
      show d.marketMean^2/(2*V)+ -(1/(4*V))*x^2 = (2*d.marketMean^2-x^2)/(4*V) by field_simp <;> ring]
    apply div_le_div_of_nonneg_right _ (by positivity : 0 ≤ 4*V)
    nlinarith [sq_nonneg (x-2*d.marketMean)]
  have h : Integrable (fun x : ℝ => density (standardized d x)) := by
    apply (((integrable_exp_neg_mul_sq (b:=1/(4*V)) (by positivity)).const_mul
      (Real.exp (d.marketMean^2/(2*V)))).div_const (Real.sqrt (2*Real.pi))).mono'
    · have c : Continuous (fun x : ℝ => density (standardized d x)) := by
        unfold density standardized
        simp only [div_eq_mul_inv]
        have cc : Continuous (fun x : ℝ =>
            (x-d.marketMean)*((Real.sqrt (d.marketVariance+d.signalVariance))⁻¹)) :=
          (continuous_id.sub continuous_const).mul continuous_const
        exact (Real.continuous_exp.comp (((cc.pow 2).neg).mul continuous_const)).mul continuous_const
      exact c.aestronglyMeasurable
    · refine eventually_of_forall fun x => ?_
      rw [Real.norm_eq_abs,abs_of_nonneg (by unfold density; positivity : 0 ≤ density (standardized d x))]
      exact div_le_div_of_nonneg_right (he x) (Real.sqrt_nonneg _)
  exact (h.div_const (Real.sqrt V)).const_mul _

def printed (d : Data) (x : Menu) :=
  ∀ y, 0 ≤ x.commission y ∧ 0 ≤ agent d x y (d.efficiency*x.commission y) ∧
       IntegrableOn x.commission (Iic y)
theorem printedIff (hd : (model ()).accepts d) (x : Menu) :
    printed d x ↔ (model ()).feasible d x := by
  have resp (y : ℝ) := (effortGap hd x y 0).2.1
  unfold printed
  simp only [resp]
  refine ⟨fun h => ⟨h,?_⟩,fun h => h.1⟩
  have nn : 0 ≤ᵐ[volume] ceilingFee d := by
    have hk := hd.2.2.2.2.2
    exact eventually_of_forall fun y => by
      change 0 ≤ ceilingFee d y
      unfold ceilingFee density
      positivity
  have b := (hasFiniteIntegral_iff_ofReal nn).mp (envelopeIntegrable hd).2
  exact (lt_of_le_of_lt (lintegral_mono (fun y =>
    ENNReal.ofReal_le_ofReal (pointwise hd x y (h y).1))) b).ne

theorem entireMenu (hd : (model ()).accepts d) (x : Menu) (v : EReal) :
    (printed d x ∧ (model ()).value d x=v) ↔
    ∃ z, (submitted ()).feasible d (x,z) ∧ (submitted ()).value d (x,z)=v := by
  obtain ⟨z,⟨hz,hf,hv⟩,_⟩ := allContracts hd x
  rw [printedIff hd x,hf,hv]
  constructor
  · exact fun h => ⟨z,h⟩
  · rintro ⟨w,hw,hv⟩
    have e : w = z := strict.injective (hw.1.trans hz.symm)
    subst w
    exact ⟨hw,hv⟩
#print axioms tailNonneg
#print axioms pointwise
#print axioms envelopeIntegrable
#print axioms printedIff
#print axioms entireMenu
end
end Menu26
