import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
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
-- import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
-- import Mathlib.MeasureTheory.Integral.IntegralEqImproper
-- import Mathlib.MeasureTheory.Integral.DominatedConvergence
-- import Mathlib.Tactic.FieldSimp
namespace Agents
open WholeReference MeasureTheory Set Filter
open scoped Topology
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
theorem existsQuantile (hd : (gold ()).accepts d) : ∃ y, cdf y = fraction d := by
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
theorem threshold (hd : (gold ()).accepts d) {y : ℝ} (hy : cdf y = fraction d) :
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

def phi (x : ℝ) := Real.exp (-(x*x/2))/Real.sqrt (2*Real.pi)
theorem phiEq : phi = density := by funext x; unfold phi density; ring_nf
def partialInt (f : ℝ → ℝ) (b : ℝ) := ∫ z, if z ≤ b then f z else 0
theorem partEq : partialInt phi = cdf := by
  rw [phiEq]; exact funext (whole density)
def mark (f : ℝ → ℝ) := 0 < ∫ z, f z + phi z
theorem marker (f : ℝ → ℝ) (h : ∀ z, 0 ≤ f z) : mark f ↔ Integrable f := by
  unfold mark
  rw [phiEq]
  constructor
  · intro good
    by_contra bad
    have notI : ¬ Integrable (fun z => f z + density z) := by
      intro hi
      apply bad
      have e : (fun z => f z + density z) - density = f := funext fun z => add_sub_cancel_right _ _
      exact e ▸ hi.sub integrable
    rw [integral_undef notI] at good
    exact good.false
  · intro hf
    rw [integral_add hf integrable,normalized]
    exact add_pos_of_nonneg_of_pos (integral_nonneg h) zero_lt_one
theorem region (x : Menu) (h : ∀ z, 0 ≤ x.commission z) (b : ℝ) :
    mark (fun z => if z ≤ b then x.commission z else 0) ↔ IntegrableOn x.commission (Iic b) := by
  rw [marker _ (fun z => by split; exact h z; exact le_rfl)]
  simpa [Set.indicator] using (integrable_indicator_iff (μ:=volume) (f:=x.commission)
    (measurableSet_Iic (a:=b)))
def net (d : Data) (x : Menu) (z : ℝ) :=
  let a := x.commission z
  let y := standardized d z
  (d.efficiency*(d.wholesale-d.cost)*a-(d.efficiency/2)*(a*a)) *
    (phi y/Real.sqrt (d.marketVariance+d.signalVariance)) -
      share d*(1-partialInt phi y)*a
theorem netEq (hd : (gold ()).accepts d) (x : Menu) : net d x = earningsDensity d x := by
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
  rw [q, Real.sqrt_div (by norm_num), Real.sqrt_one, partEq,phiEq]
  ring
theorem measurableNet (x : Menu) (h : ∀ a, IntegrableOn x.commission (Iic a)) :
    AEStronglyMeasurable (earningsDensity d x) volume := by
  have union : (⋃ n : ℕ, Iic (n:ℝ)) = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨n,hn⟩ := exists_nat_gt y
    exact mem_iUnion.mpr ⟨n,hn.le⟩
  have hr : AEMeasurable x.commission (volume.restrict (⋃ n : ℕ, Iic (n:ℝ))) :=
    aemeasurable_iUnion_iff.mpr fun n => (h n).aemeasurable
  rw [union,Measure.restrict_univ] at hr
  have hz : Continuous (standardized d) := (continuous_id.sub continuous_const).div_const _
  have hp : Continuous density := by
    unfold density
    exact ((((continuous_id.pow 2).neg).div_const _).exp).div_const _
  have f := (hp.comp hz).measurable.aemeasurable (μ:=volume)
  have g := (cont.comp hz).measurable.aemeasurable (μ:=volume)
  apply AEMeasurable.aestronglyMeasurable
  change AEMeasurable (fun z => earningsDensity d x z) volume
  simp only [earningsDensity,pow_two]
  exact ((((aemeasurable_const.mul hr).sub (aemeasurable_const.mul (hr.mul hr))).mul
    aemeasurable_const).mul f).sub ((aemeasurable_const.mul (aemeasurable_const.sub g)).mul hr)

theorem lower (x : Menu) (h : ∀ a, IntegrableOn x.commission (Iic a))
    (hp : ∀ a, 0 ≤ envelope d x a) : 0 ≤ x.constant := by
  have lim := (tendsto_const_nhds (x:=x.constant)).add
    ((tendsto_const_nhds (x:=share d)).mul (tail h))
  simpa using ge_of_tendsto lim (eventually_of_forall hp)

theorem same (hd : (gold ()).accepts d) (x : Menu) (y : ℝ) :
    (submitted ()).feasible d (x,y) ↔ cdf y = fraction d ∧ (gold ()).feasible d x := by
  change (partialInt phi y = fraction d ∧ ((∀ z, 0 ≤ x.commission z) ∧ 0 ≤ x.constant) ∧
    (∀ b, mark (fun z => if z ≤ b then x.commission z else 0)) ∧
    (∀ b, 0 ≤ x.constant + share d * partialInt x.commission b) ∧
    mark (fun z => |net d x z|)) ↔ _
  rw [partEq, netEq hd, marker _ (fun z => abs_nonneg _)]
  constructor
  · rintro ⟨q,⟨a,_⟩,b,c,e⟩
    have h := fun t => (region x a t).mp (b t)
    refine ⟨q,fun t => ⟨a t,?_,h t⟩,(integrable_norm_iff (measurableNet (d:=d) x h)).mp ?_⟩
    · unfold envelope
      rw [← whole]
      exact c t
    · simpa only [Real.norm_eq_abs] using e
  · rintro ⟨q,z,k⟩
    have h := fun t => (z t).1
    refine ⟨q,⟨h,lower x (fun t => (z t).2.2) (d:=d) (fun t => (z t).2.1)⟩,
      fun t => (region x h t).mpr (z t).2.2,?_,k.abs⟩
    intro t
    unfold partialInt
    rw [whole]
    exact (z t).2.1
theorem profit (hd : (gold ()).accepts d) (x : Menu) {y : ℝ} (hy : cdf y = fraction d) :
    (submitted ()).value d (x,y) = (gold ()).value d x := by
  change (d.wholesale-d.cost)*(y/Real.sqrt (totalPrecision d)+d.marketMean)-x.constant+
    (∫ z, net d x z) = -x.constant+(d.wholesale-d.cost)*(orderQuantile d+d.marketMean)+
      ∫ z, earningsDensity d x z
  rw [threshold hd hy,netEq hd]
  ring
end Agents
open Agents
theorem effective : PlanGraph.Equivalent (gold ()) (submitted ()) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x hx
    obtain ⟨y,q⟩ := existsQuantile hd
    exact ⟨(x,y),(same hd x y).mpr ⟨q,hx⟩,rfl,profit hd x q⟩
  · rintro d hd ⟨x,y⟩ hx
    obtain ⟨q,h⟩ := (same hd x y).mp hx
    exact ⟨x,h,rfl,(profit hd x q).symm⟩
namespace TotalProfit
open WholeReference MeasureTheory Set
def legal (d : Data) (x : Menu) : Prop :=
  ∀ y, 0 ≤ x.commission y ∧ 0 ≤ envelope d x y ∧
    Integrable x.commission (volume.restrict (Iic y))
-- none is the permitted negative infinite profit, never zero.
def score (d : Data) (x : Menu) : Option ℝ :=
  if Integrable (earningsDensity d x) then some ((gold ()).value d x) else none
theorem finite (d : Data) (x : Menu) (r : ℝ) :
    legal d x ∧ score d x = some r ↔ (gold ()).feasible d x ∧ (gold ()).value d x = r := by
  unfold score
  change _ ↔ (legal d x ∧ Integrable (earningsDensity d x) volume) ∧ (gold ()).value d x = r
  split <;> simp [*, and_assoc]
theorem fullGraph {d : Data} (hd : (gold ()).accepts d) (x : Menu) (r : ℝ) :
    legal d x ∧ score d x = some r ↔
    ∃ y : ℝ, (submitted ()).feasible d (x,y) ∧ (submitted ()).value d (x,y) = r := by
  rw [finite]
  constructor
  · rintro ⟨hx, rfl⟩
    obtain ⟨y,h⟩ := existsQuantile hd
    exact ⟨y, (same hd x y).mpr ⟨h,hx⟩,profit hd x h⟩
  · rintro ⟨y,hy,hval⟩
    obtain ⟨q,h⟩ := (same hd x y).mp hy
    exact ⟨h,(profit hd x q).symm.trans hval⟩
def freeMenu : Menu := ⟨fun _ => 0,0⟩
theorem available (d : Data) : ∃ r, legal d freeMenu ∧ score d freeMenu = some r := by
  refine ⟨_, (finite d freeMenu _).mpr ⟨?_, rfl⟩⟩
  change legal d freeMenu ∧ Integrable (earningsDensity d freeMenu) volume
  constructor
  · intro y
    simp [freeMenu, envelope]
  · have z : earningsDensity d freeMenu = 0 := by funext t; simp [earningsDensity, freeMenu]
    rw [z]
    exact integrable_zero _ _ _
def beats (a b : Option ℝ) : Prop :=
  ∀ t : ℝ, b = some t → ∃ r : ℝ, a = some r ∧ t ≤ r
theorem optimal {d : Data} (hd : (gold ()).accepts d) (x : Menu) :
    (legal d x ∧ ∀ z, legal d z → beats (score d x) (score d z)) ↔
      ∃ y : ℝ, (submitted ()).feasible d (x,y) ∧
        ∀ (z : Menu) (u : ℝ), (submitted ()).feasible d (z,u) →
          (submitted ()).value d (z,u) ≤ (submitted ()).value d (x,y) := by
  constructor
  · rintro ⟨hx,hbest⟩
    obtain ⟨a,ha,he⟩ := available d
    obtain ⟨r,hr,_⟩ := hbest freeMenu ha a he
    obtain ⟨y,hy,hval⟩ := (fullGraph hd x r).mp ⟨hx,hr⟩
    refine ⟨y,hy,?_⟩
    intro z u hu
    obtain ⟨hz,hv⟩ := (fullGraph hd z _).mpr ⟨u,hu,rfl⟩
    obtain ⟨b,hb,hb'⟩ := hbest z hz _ hv
    have eq : r = b := Option.some.inj (hr.symm.trans hb)
    rw [hval,eq]
    exact hb'
  · rintro ⟨y,hy,best⟩
    obtain ⟨hx,hv⟩ := (fullGraph hd x _).mpr ⟨y,hy,rfl⟩
    refine ⟨hx,?_⟩
    intro z hz t ht
    obtain ⟨u,hu,he⟩ := (fullGraph hd z t).mp ⟨hz,ht⟩
    exact ⟨_,hv,he ▸ best z u hu⟩
end TotalProfit
end
#print axioms TotalProfit.fullGraph
#print axioms TotalProfit.available
#print axioms TotalProfit.optimal

#check TotalProfit.optimal

theorem R13exact : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by intro p; cases p; exact effective
#print axioms R13exact
#check R13exact
#check TotalProfit.fullGraph
#check TotalProfit.available
#check TotalProfit.optimal
