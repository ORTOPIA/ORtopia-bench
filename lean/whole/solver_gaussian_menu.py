"""Separate selected and universal moment requirements for Gaussian contracts.

A one-sided exponential payoff has a nonnegative supporting commission.
Tilting the Gaussian bounds expected seller revenue at each precision.
The chosen information cost makes precision one optimal, where the
posterior is a point mass. At precision one half the density instead
cancels the exponential in the squared commission. A universal second
moment condition therefore excludes the same public contract.
"""

IMPORTS = ("Mathlib.Probability.Distributions.Gaussian",
           "Mathlib.Tactic.NormNum",
           "Mathlib.Tactic.Linarith",
           "Mathlib.Tactic.Positivity",
           "Mathlib.Tactic.Ring",
           "Mathlib.Tactic.FieldSimp",
           "Mathlib.Analysis.Calculus.Deriv.Add",
           "Mathlib.Analysis.Calculus.Deriv.Mul",
           "Mathlib.Analysis.Calculus.Deriv.Pow")


def applicable(reference, compiled):
    return (compiled.get("observe") == "(Prod.fst x)"
            and all(t in reference for t in (
                "structure ContractData", "def posterior", "def sellerPay",
                "def payoff", "gaussianReal", "derivWithin", "x.precision"))
            and all(t in compiled.get("feasible", "") for t in (
                ".commission", ".priorVariance", ".mean", "Real.exp", "Real.sqrt", "Integrable")))


def source(reference, compiled):
    if not applicable(reference, compiled):
        raise ValueError("expected a menu with Gaussian posterior and moment conditions")
    return _PROOF


_PROOF = """
open WholeReference MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace ContractProbe

open WholeReference

private def gd : ContractData := ⟨0,1,0,0,1/2,-1,fun s => 8*(1-s)+(1-s)^2⟩

private theorem accepted : (gold ()).accepts gd := by
  refine ⟨zero_le_one,le_rfl,by norm_num [gd],by norm_num [gd],by norm_num [gd],by norm_num [gd],?_⟩
  have slope : Set.EqOn (derivWithin gd.infoCost domain) (fun t => -8-2*(1-t)) domain := by
    intro t ht
    have a : HasDerivAt (fun s : ℝ => 1-s) (-1) t := (hasDerivAt_id' t).const_sub 1
    have h : HasDerivAt gd.infoCost (-8-2*(1-t)) t := by
      convert (a.const_mul 8).add (a.pow 2) using 1
      norm_num
      ring
    exact h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioc 0 1 t ht)
  intro s hs
  constructor
  · rw [slope hs]
    change -8-2*(1-s) < 0
    have h : s ≤ 1 := hs.2
    linarith
  · have a : HasDerivAt (fun t : ℝ => 1-t) (-1) s := (hasDerivAt_id' s).const_sub 1
    have b : HasDerivAt (fun t : ℝ => -8-2*(1-t)) 2 s := by
      convert (a.const_mul 2).const_sub (-8) using 1
      norm_num
    have unique : UniqueDiffWithinAt ℝ domain s := uniqueDiffOn_Ioc 0 1 s hs
    rw [derivWithin_congr slope (slope hs), b.hasDerivWithinAt.derivWithin unique]
    norm_num

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

private theorem tilted (v : ℝ) (h0 : 0 < v) (h1 : v ≤ 1) :
    Integrable (fun x : ℝ => Real.exp (x^2/3)) (gaussianReal 0 v.toNNReal) ∧
    (∫ x : ℝ, Real.exp (x^2/3) ∂(gaussianReal 0 v.toNNReal)) ≤ 1 + 3*v := by
  let d := 1 - 2*v/3
  have hd : 0 < d := by dsimp [d]; linarith
  have hv : v.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr h0).ne'
  have hw : 0 < v/d := div_pos h0 hd
  have hw' : (v/d).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hw).ne'
  let f := fun x : ℝ => (gaussianPDFReal 0 v.toNNReal x).toNNReal
  have hf : Measurable f := (measurable_gaussianPDFReal 0 v.toNNReal).real_toNNReal
  have hpdf : gaussianPDF 0 v.toNNReal = (fun x => (f x : ℝ≥0∞)) := rfl
  have factor : (fun x : ℝ => f x • Real.exp (x^2/3)) =
      fun x => (Real.sqrt d)⁻¹ * gaussianPDFReal 0 (v/d).toNNReal x := by
    funext x
    have hexp : -x^2/(2*v) + x^2/3 = -x^2/(2*(v/d)) := by
      rw [← mul_div_assoc, div_div_eq_mul_div]
      dsimp [d]
      field_simp
      ring
    have hnorm : (Real.sqrt (2*Real.pi*v))⁻¹ =
        (Real.sqrt d)⁻¹ * (Real.sqrt (2*Real.pi*(v/d)))⁻¹ := by
      rw [← mul_inv_rev, ← Real.sqrt_mul' _ hd.le, ← mul_div_assoc, div_mul_cancel₀ _ hd.ne']
    dsimp only [f]
    rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (gaussianPDFReal_nonneg _ _ _)]
    simp only [gaussianPDFReal, sub_zero, Real.coe_toNNReal _ h0.le, Real.coe_toNNReal _ hw.le]
    rw [mul_assoc, ← Real.exp_add, hexp, hnorm, mul_assoc]
  rw [gaussianReal_of_var_ne_zero _ hv, hpdf]
  constructor
  · rw [integrable_withDensity_iff_integrable_smul hf, factor]
    exact (integrable_gaussianPDFReal _ _).const_mul _
  · rw [integral_withDensity_eq_integral_smul hf, factor, integral_mul_left,
        integral_gaussianPDFReal_eq_one _ hw', mul_one]
    have hsmall : d ≤ Real.sqrt d := by
      rw [Real.le_sqrt hd.le hd.le]
      exact pow_two d ▸ mul_le_of_le_one_right hd.le (by dsimp [d]; linarith)
    have hbound : 1 ≤ (1+3*v)*d := by
      dsimp [d]
      nlinarith [mul_nonneg h0.le (sub_nonneg.mpr h1)]
    rw [← one_div, div_le_iff (Real.sqrt_pos.mpr hd)]
    exact hbound.trans (mul_le_mul_of_nonneg_left hsmall (by positivity))

open MeasureTheory
private def commission (x : ℝ) := if 0 ≤ x then (2*x/3)*Real.exp (x^2/3) else 0
private theorem divergent : ¬ Integrable (fun x : ℝ => commission x ^ 2 *
    ((1 / Real.sqrt (3/4)) * (Real.exp (- (((x-0) / Real.sqrt (3/4))^2 / 2)) /
      Real.sqrt (2 * Real.pi)))) volume := by
  intro h
  let c : ℝ := (2/3 : ℝ)^2 * (1 / Real.sqrt (3/4)) / Real.sqrt (2 * Real.pi)
  have hc : 0 < c := by
    dsimp [c]
    positivity
  have fi : IntegrableOn (fun _ : ℝ => c) (Set.Ici 1) volume := by
    apply (h.integrableOn (s := Set.Ici 1)).mono' aestronglyMeasurable_const
    apply (ae_restrict_mem measurableSet_Ici).mono
    intro x hx
    change 1 ≤ x at hx
    have hx0 : 0 ≤ x := zero_le_one.trans hx
    have cancel : - (((x-0) / Real.sqrt (3/4))^2 / 2) = -(x^2/3 + x^2/3) := by
      rw [sub_zero,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3/4)]
      ring
    simp only [Real.norm_eq_abs,abs_of_pos hc,commission,if_pos hx0,mul_pow,cancel]
    rw [sq (Real.exp _),← Real.exp_add]
    calc
      c ≤ c*x^2 := le_mul_of_one_le_right hc.le (one_le_pow_of_one_le hx _)
      _ = c*x^2*(Real.exp (x^2/3 + x^2/3)*Real.exp (-(x^2/3 + x^2/3))) := by
        rw [← Real.exp_add,← sub_eq_add_neg,sub_self,Real.exp_zero,mul_one]
      _ = _ := by
        dsimp [c]
        ring
  have finite := (integrableOn_const.mp fi).resolve_left hc.ne'
  rw [Real.volume_Ici] at finite
  exact lt_irrefl _ finite
private def reward (x : ℝ) := Real.exp ((max 0 x)^2/3) - 1
private def menu : Menu := ⟨commission, fun x => reward x - commission x*(x+commission x/2)⟩
private theorem pay (a b : ℝ) :
    sellerPay menu a b = reward b + commission b * (a-b) := by
  dsimp [sellerPay,menu]
  ring
private theorem honest (a : ℝ) : sellerPay menu a a = reward a := by simp [pay]
private theorem payNonneg (a : ℝ) : 0 ≤ reward a := by
  exact sub_nonneg.mpr (Real.one_le_exp (by positivity))
private theorem ic (a b : ℝ) : sellerPay menu a b ≤ sellerPay menu a a := by
  rw [honest,pay]
  rcases le_total 0 b with h|h
  · have h1 : b^2/3 + (2*b/3)*(a-b) ≤ (max 0 a)^2/3 := by
      nlinarith [mul_le_mul_of_nonneg_left (le_max_right 0 a) h, sq_nonneg (max 0 a - b)]
    have h2 := Real.add_one_le_exp ((max 0 a)^2/3 - b^2/3)
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (b^2/3)).le
    rw [← Real.exp_add,sub_add_cancel] at h3
    have h4 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (b^2/3)).le
    unfold reward commission
    rw [if_pos h,max_eq_right h]
    linarith only [h3,h4]
  · rcases h.eq_or_lt with rfl|hb
    · simpa [commission,reward] using payNonneg a
    · have h0 : commission b = 0 := if_neg (not_le.mpr hb)
      have h2 : reward b = 0 := by simp [reward,max_eq_left h]
      rw [h0,h2,zero_mul,add_zero]
      exact payNonneg a
private theorem pointLaw : posterior gd 1 = Measure.dirac 0 := by
  simp [posterior,gd,gaussianReal_zero_var]
private theorem atomic (f : ℝ → ℝ) : Integrable f (posterior gd 1) := by
  rw [pointLaw]
  apply (integrable_const (f 0)).congr
  rw [ae_dirac_eq]
  exact rfl
private theorem payOne : payoff gd menu 1 = 0 := by
  rw [payoff,pointLaw,integral_dirac,honest]
  norm_num [reward,gd]
private theorem allowed
    (gauss : ∀ v : ℝ, 0 < v → v ≤ 1 →
      Integrable (fun x : ℝ => Real.exp (x^2/3)) (gaussianReal 0 v.toNNReal) ∧
      (∫ x : ℝ, Real.exp (x^2/3) ∂(gaussianReal 0 v.toNNReal)) ≤ 1 + 3*v) :
    (gold ()).feasible gd (⟨menu,1⟩ : Decision) := by
  refine ⟨⟨zero_lt_one,le_rfl⟩,?_,ic,?_,payOne.ge,atomic _,atomic _⟩
  · intro a
    change 0 ≤ commission a
    unfold commission
    split <;> positivity
  rintro s ⟨lo,hi⟩
  rw [payOne]
  rcases hi.eq_or_lt with rfl|lt
  · exact ⟨atomic _,payOne.le⟩
  let v := 1 - s^2
  have v0 : 0 < v := by dsimp [v]; nlinarith
  have v1 : v ≤ 1 := sub_le_self _ (sq_nonneg _)
  have eq : posterior gd s = gaussianReal 0 v.toNNReal := by simp [posterior,gd,v]
  have g := gauss v v0 v1
  rw [← eq] at g
  have bounded (x : ℝ) : reward x ≤ Real.exp (x^2/3) - 1 := by
    unfold reward
    apply sub_le_sub_right
    rw [Real.exp_le_exp]
    rcases le_total 0 x with h|h
    · rw [max_eq_right h]
    · rw [max_eq_left h]
      nlinarith
  have cont : Continuous reward := by
    exact (Real.continuous_exp.comp (((continuous_const.max continuous_id).pow 2).div_const 3)).sub continuous_const
  haveI : IsProbabilityMeasure (posterior gd s) := by unfold posterior; infer_instance
  have gi : Integrable (fun x : ℝ => Real.exp (x^2/3) - 1) (posterior gd s) :=
    g.1.sub (integrable_const 1)
  have yr : Integrable reward (posterior gd s) := by
    apply gi.mono' cont.aestronglyMeasurable
    exact Filter.eventually_of_forall (fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (payNonneg x)]; exact bounded x)
  have h := integral_mono yr gi bounded
  rw [integral_sub g.1 (integrable_const (1:ℝ)), integral_const] at h
  rw [measure_univ] at h
  norm_num only [ENNReal.one_toReal,one_smul] at h
  simp only [honest,payoff]
  refine ⟨yr,?_⟩
  change (∫ x, reward x ∂posterior gd s) - (8*(1-s)+(1-s)^2) ≤ 0
  have h2 : 3*v ≤ 8*(1-s)+(1-s)^2 := by dsimp [v]; nlinarith
  apply sub_nonpos.mpr
  exact h.trans ((sub_le_sub_right g.2 1).trans (by linarith only [h2]))
end ContractProbe
open ContractProbe
def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 1800000 =>
    apply Pilot.Finding.different
    intro h
    refine PlanGraph.refOnly (a := gold ()) (b := submitted ()) gd
      (⟨menu,1⟩ : Decision) accepted (allowed tilted) ?_ (h ())
    rintro ⟨⟨m,f,u⟩,hyp,hp,_⟩
    change m = menu at hp
    subst m
    have r : 0 < (1/2:ℝ) ∧ (1/2:ℝ) ≤ 1 ∧ 0 < gd.priorVariance * (1 - (1/2:ℝ)^2) := by
      norm_num [gd]
    have pdf := hyp.2.2.1 (1/2) r
    have law := (hyp.2.2.2.1 (1/2) r).2.2.2
    have v : gd.priorVariance * (1 - (1/2:ℝ)^2) = 3/4 := by norm_num [gd]
    rw [v] at pdf
    dsimp only at pdf
    change Integrable (fun x => commission x ^ 2 * f (1/2) x) volume at law
    simp only [pdf] at law
    exact divergent law
  | exact .unknown
#print axioms finding
#reduce finding.status
end
"""
