import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 12000000
set_option maxRecDepth 4500
set_option linter.unusedVariables false
set_option autoImplicit false
open WholeReference
noncomputable section
open Classical

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

private def std472 (x : ℝ) : ℝ := Real.exp (-(x*x/2)) / Real.sqrt (2 * Real.pi)
private def F472 (x : ℝ) : ℝ := ∫ t in Iic x, gaussianPDFReal 0 1 t
private def cdf472 (x : ℝ) : ℝ := ∫ t : ℝ, if t ≤ x then std472 t else 0
private def ratio472 (d : ContractData) : ℝ := (d.emergency-d.unitCost)/(d.emergency-d.salvage)
private def quant472 (d : ContractData) := sSup {x : ℝ | cdf472 x = ratio472 d}

private theorem std_eq472 (x : ℝ) : std472 x = gaussianPDFReal 0 1 x := by
  simp only [std472,gaussianPDFReal,sub_zero,NNReal.coe_one,mul_one,div_eq_mul_inv,pow_two,neg_mul]
  rw [mul_comm (Real.sqrt _)⁻¹]

private theorem cdf_eq472 (x : ℝ) : cdf472 x = F472 x := by
  unfold cdf472 F472
  rw [← integral_indicator measurableSet_Iic]
  apply integral_congr_ae
  filter_upwards with a
  by_cases h : a ≤ x
  · simp [Set.indicator,h,std_eq472]
  · simp [Set.indicator,h]

private theorem prob_eq472 (x : ℝ) : ((gaussianReal 0 1) (Iic x)).toReal = F472 x := by
  rw [gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  rfl

private theorem sub_F472 (a b : ℝ) : F472 b - F472 a = ∫ t in a..b, gaussianPDFReal 0 1 t :=
  intervalIntegral.integral_Iic_sub_Iic (integrable_gaussianPDFReal _ _).integrableOn
    (integrable_gaussianPDFReal _ _).integrableOn

private theorem F_strict472 : StrictMono F472 := by
  intro a b hab
  apply sub_pos.mp
  rw [sub_F472,intervalIntegral.integral_of_le hab.le]
  apply (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ (gaussianPDFReal_nonneg _ _))
    (integrable_gaussianPDFReal _ _).integrableOn).mpr
  have hs : Function.support (gaussianPDFReal 0 1) = univ :=
    Set.eq_univ_of_forall (fun x => (gaussianPDFReal_pos 0 1 x one_ne_zero).ne')
  rw [hs,univ_inter,Real.volume_Ioc]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)

private theorem F_cont472 : Continuous F472 := by
  have h : F472 = fun x => (∫ t in (0:ℝ)..x, gaussianPDFReal 0 1 t) + F472 0 := by
    funext x
    rw [← sub_F472,sub_add_cancel]
  rw [h]
  exact ((integrable_gaussianPDFReal _ _).continuous_primitive _).add continuous_const

private theorem F_bottom472 : Tendsto F472 atBot (𝓝 0) := by
  have h := intervalIntegral_tendsto_integral_Iic (0:ℝ)
    (integrable_gaussianPDFReal 0 1).integrableOn (tendsto_id : Tendsto (fun t : ℝ => t) atBot atBot)
  have ht : Tendsto (fun x : ℝ => F472 0 - (∫ t in x..(0:ℝ), gaussianPDFReal 0 1 t)) atBot
      (𝓝 (F472 0 - F472 0)) := tendsto_const_nhds.sub h
  simpa only [← sub_F472,sub_sub_cancel,sub_self] using ht

private theorem F_top472 : Tendsto F472 atTop (𝓝 1) := by
  have h := intervalIntegral_tendsto_integral_Ioi (0:ℝ)
    (integrable_gaussianPDFReal 0 1).integrableOn (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)
  have hi : F472 0 + (∫ t in Ioi (0:ℝ), gaussianPDFReal 0 1 t) = 1 := by
    unfold F472
    rw [← compl_Iic,integral_add_compl measurableSet_Iic (integrable_gaussianPDFReal _ _),
      integral_gaussianPDFReal_eq_one _ one_ne_zero]
  have ht : Tendsto (fun x : ℝ => F472 0 + (∫ t in (0:ℝ)..x, gaussianPDFReal 0 1 t)) atTop
      (𝓝 (F472 0 + (∫ t in Ioi (0:ℝ), gaussianPDFReal 0 1 t))) := tendsto_const_nhds.add h
  rw [hi] at ht
  simpa only [← sub_F472,add_sub_cancel] using ht

-- The Gaussian distribution function is continuous, strictly increasing and
-- has limits zero and one. The two quantile specifications thus coincide.
private theorem quant_eq472 (d : ContractData) (hd : (model ()).accepts d) :
    quant472 d = criticalFractile d := by
  have hs := hd.2.2.1
  have he := hd.2.2.2.1
  have hp : 0 < d.emergency - d.salvage := sub_pos.mpr (hs.trans he)
  have h0 : 0 < ratio472 d := div_pos (sub_pos.mpr he) hp
  have h1 : ratio472 d < 1 := (div_lt_one hp).mpr (sub_lt_sub_left hs _)
  obtain ⟨x,hx⟩ := intermediate_value_univ₂_eventually₂
    F_cont472 (continuous_const (y := ratio472 d))
    (F_bottom472.eventually (gt_mem_nhds h0) |>.mono (fun _ hz => le_of_lt hz))
    (F_top472.eventually (lt_mem_nhds h1) |>.mono (fun _ hz => le_of_lt hz))
  change F472 x = ratio472 d at hx
  have hq : quant472 d = x := by
    apply IsGreatest.csSup_eq
    refine ⟨show cdf472 x = _ from (cdf_eq472 x).trans hx,?_⟩
    intro y hy
    change cdf472 y = ratio472 d at hy
    apply F_strict472.le_iff_le.mp
    rw [hx,← cdf_eq472,hy]
  rw [hq]
  symm
  apply IsLeast.csInf_eq
  refine ⟨?_,?_⟩
  · change ratio472 d ≤ (gaussianReal 0 1 (Iic x)).toReal
    rw [prob_eq472,hx]
  · intro y hy
    change ratio472 d ≤ (gaussianReal 0 1 (Iic y)).toReal at hy
    apply F_strict472.le_iff_le.mp
    rw [hx,← prob_eq472]
    exact hy

private def sigma472 (d : ContractData) (s : ℝ) := Real.sqrt d.priorVariance * Real.sqrt (1-s*s)
private def density472 (m σ x : ℝ) : ℝ := std472 ((x-m)/σ) / σ
private def E472 (d : ContractData) (s : ℝ) (f : ℝ → ℝ) : ℝ :=
  if sigma472 d s = 0 then f d.mean
  else ∫ x : ℝ, f x * density472 d.mean (sigma472 d s) x
private def N472 (d : ContractData) (s : ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  if sigma472 d s = 0 then ENNReal.ofReal |f d.mean|
  else ∫⁻ x : ℝ, ENNReal.ofReal (|f x| * density472 d.mean (sigma472 d s) x)

private theorem variance472 (d : ContractData) (s : ℝ) (hv : 0 ≤ d.priorVariance)
    (hs : s ∈ domain) :
    posterior d s = gaussianReal d.mean (Real.toNNReal ((sigma472 d s)^2)) := by
  have h : 0 ≤ 1 - s*s := by nlinarith only [hs.1,hs.2]
  unfold posterior sigma472
  rw [mul_pow,Real.sq_sqrt hv,Real.sq_sqrt h,pow_two]

private theorem density_eq472 (m σ x : ℝ) (hs : 0 ≤ σ) :
    density472 m σ x = gaussianPDFReal m (Real.toNNReal (σ^2)) x := by
  unfold density472 std472 gaussianPDFReal
  rw [Real.coe_toNNReal _ (sq_nonneg _),Real.sqrt_mul' _ (sq_nonneg σ), Real.sqrt_sq hs]
  have e : -((x-m)/σ * ((x-m)/σ)/2) = -(x-m)^2 / (2*σ^2) := by
    rw [← pow_two,div_pow]
    simp only [div_eq_mul_inv,mul_inv]
    ring
  rw [e]
  simp only [div_eq_mul_inv,mul_inv]
  ring

private theorem vne472 {σ : ℝ} (hs : σ ≠ 0) : Real.toNNReal (σ^2) ≠ 0 := by
  intro he
  have h := Real.coe_toNNReal _ (sq_nonneg σ)
  rw [he,NNReal.coe_zero] at h
  exact (sq_pos_of_ne_zero hs).ne h

private theorem exp_eq472 (d : ContractData) (s : ℝ) (hv : 0 ≤ d.priorVariance)
    (hs : s ∈ domain) (f : ℝ → ℝ) :
    E472 d s f = ∫ x : ℝ, f x ∂posterior d s := by
  rw [variance472 d s hv hs]
  unfold E472
  have hz : 0 ≤ sigma472 d s := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  by_cases h : sigma472 d s = 0
  · rw [if_pos h,h,zero_pow (by decide : 2 ≠ 0),Real.toNNReal_zero,gaussianReal_zero_var,integral_dirac]
  rw [if_neg h,gaussianReal_of_var_ne_zero _ (vne472 h)]
  let v := Real.toNNReal ((sigma472 d s)^2)
  let g := fun x => (gaussianPDFReal d.mean v x).toNNReal
  have hg : Measurable g := (measurable_gaussianPDFReal _ _).real_toNNReal
  change _ = ∫ x, f x ∂(volume.withDensity (fun t => (g t : ℝ≥0∞)))
  rw [integral_withDensity_eq_integral_smul hg]
  apply integral_congr_ae
  filter_upwards with x
  rw [density_eq472 _ _ _ hz, NNReal.smul_def,smul_eq_mul]
  dsimp only [g]
  rw [Real.coe_toNNReal _ (gaussianPDFReal_nonneg _ _ _), mul_comm]

private theorem norm_eq472 (d : ContractData) (s : ℝ) (hv : 0 ≤ d.priorVariance)
    (hs : s ∈ domain) (f : ℝ → ℝ) (hm : Measurable f) :
    N472 d s f = ∫⁻ x, ENNReal.ofReal ‖f x‖ ∂posterior d s := by
  rw [variance472 d s hv hs]
  unfold N472
  have hz : 0 ≤ sigma472 d s := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  by_cases h : sigma472 d s = 0
  · rw [if_pos h,h,zero_pow (by decide : 2 ≠ 0),Real.toNNReal_zero,gaussianReal_zero_var,
      lintegral_dirac,Real.norm_eq_abs]
  rw [if_neg h,gaussianReal_of_var_ne_zero _ (vne472 h),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hm.norm.ennreal_ofReal]
  apply lintegral_congr
  intro x
  rw [Pi.mul_apply,Real.norm_eq_abs,density_eq472 _ _ _ hz,ENNReal.ofReal_mul (abs_nonneg _),mul_comm]
  rfl

private theorem int472 (d : ContractData) (s : ℝ) (hv : 0 ≤ d.priorVariance)
    (hs : s ∈ domain) (f : ℝ → ℝ) (hm : Measurable f) :
    N472 d s f < ⊤ ↔ Integrable f (posterior d s) := by
  rw [norm_eq472 d s hv hs f hm,← hasFiniteIntegral_iff_norm]
  exact ⟨fun hi => ⟨hm.aestronglyMeasurable,hi⟩,fun hi => hi.2⟩

private def A472 (m : Menu) (a b : ℝ) : ℝ :=
  (a + m.commission b / 2) * m.commission b + m.transfer b
private def T472 (m : Menu) (a : ℝ) := A472 m a a
private def net472 (d : ContractData) (m : Menu) (s : ℝ) :=
  E472 d s (T472 m) - d.infoCost s
private def B472 (m : Menu) (x : ℝ) := x + m.commission x
private def Q472 (m : Menu) (x : ℝ) := m.commission x * m.commission x

private theorem swap472 (m : Menu) (a b : ℝ) : A472 m a b = sellerPay m a b := by
  unfold A472 sellerPay
  rw [mul_comm]

private theorem net_eq472 (d : ContractData) (m : Menu) (s : ℝ)
    (hv : 0 ≤ d.priorVariance) (hs : s ∈ domain) : net472 d m s = payoff d m s := by
  unfold net472 payoff
  rw [exp_eq472 d s hv hs]
  simp only [T472,swap472]

-- Truth telling makes the commission and the truthful utility monotone.
-- Hence measurability of both menu coordinates is automatic.
private theorem meas472 (m : Menu) (nonneg : ∀ a, 0 ≤ m.commission a)
    (ic : ∀ a b, sellerPay m a b ≤ sellerPay m a a) :
    Measurable m.commission ∧ Measurable m.transfer := by
  have hmc : Monotone m.commission := by
    intro a b hab
    rcases hab.eq_or_lt with h|h
    · rw [h]
    by_contra hn
    have hp := mul_pos (sub_pos.mpr h) (sub_pos.mpr (lt_of_not_ge hn))
    have h₁ := ic a b
    have h₂ := ic b a
    unfold sellerPay at h₁ h₂
    linarith only [hp,h₁,h₂]
  have hut : Monotone (fun a => sellerPay m a a) := by
    intro a b hab
    apply le_trans _ (ic b a)
    unfold sellerPay
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add hab le_rfl) (nonneg a)) le_rfl
  have hmeas := hmc.measurable
  refine ⟨hmeas,?_⟩
  have he : m.transfer = fun a => sellerPay m a a -
      m.commission a * (a + m.commission a / 2) := by
    funext x
    unfold sellerPay
    ring
  rw [he]
  exact hut.measurable.sub (hmeas.mul (measurable_id.add (hmeas.div_const _)))

private theorem regular472 (m : Menu) (hm : Measurable m.commission ∧ Measurable m.transfer) :
    Measurable (T472 m) ∧ Measurable (B472 m) ∧ Measurable (Q472 m) :=
  ⟨((measurable_id.add (hm.1.div_const _)).mul hm.1).add hm.2,
    measurable_id.add hm.1,hm.1.mul hm.1⟩

private theorem integrable_Q472 (m : Menu) (μ : Measure ℝ) :
    Integrable (Q472 m) μ ↔ Integrable (fun x => (m.commission x)^2 / 2) μ := by
  constructor
  · intro h
    simpa only [Q472,pow_two] using h.div_const 2
  · intro h
    have he : Q472 m = fun x => (m.commission x)^2/2*2 := by
      funext x; unfold Q472; ring
    rw [he]
    exact h.mul_const _

private def submittedFeas472 (d : ContractData) (m : Menu) (s : ℝ) : Prop :=
  (Measurable m.commission ∧ Measurable m.transfer) ∧
  (∀ x, 0 ≤ m.commission x) ∧
  (∀ x y, A472 m x y ≤ A472 m x x) ∧
  s ∈ domain ∧
  (∀ t ∈ domain, net472 d m t ≤ net472 d m s) ∧
  0 ≤ net472 d m s ∧
  (∀ t ∈ domain, N472 d t (T472 m) < ⊤) ∧
  N472 d s (B472 m) < ⊤ ∧ N472 d s (Q472 m) < ⊤

private theorem source472 (d : ContractData) (m : Menu) (s : ℝ) :
    (submitted ()).feasible d (m,s) ↔ submittedFeas472 d m s := Iff.rfl

private theorem transfer472 (d : ContractData) (m : Menu) (s : ℝ) (hd : (model ()).accepts d) :
    (model ()).feasible d ⟨m,s⟩ ↔ (submitted ()).feasible d (m,s) := by
  rw [source472]
  have hv := hd.1
  have ht_eq : T472 m = (fun x => sellerPay m x x) := funext (fun x => swap472 m x x)
  constructor
  · intro h
    have hs : s ∈ domain := h.1
    have hm := meas472 m h.2.1 h.2.2.1
    obtain ⟨ht,hb,hq⟩ := regular472 m hm
    refine ⟨hm,h.2.1,?_,hs,?_,?_,?_,?_,?_⟩
    · intro x y
      rw [swap472,swap472]
      exact h.2.2.1 x y
    · intro t hdom
      rw [net_eq472 d m t hv hdom,net_eq472 d m s hv hs]
      exact (h.2.2.2.1 t hdom).2
    · rw [net_eq472 d m s hv hs]
      exact h.2.2.2.2.1
    · intro t hdom
      rw [int472 d t hv hdom _ ht]
      rw [ht_eq]
      exact (h.2.2.2.1 t hdom).1
    · rw [int472 d s hv hs _ hb]
      exact h.2.2.2.2.2.1
    · rw [int472 d s hv hs _ hq,integrable_Q472]
      exact h.2.2.2.2.2.2
  · rintro ⟨hm,hn,hic,hs,hnet,hpay,htf,hbf,hqf⟩
    obtain ⟨ht,hb,hq⟩ := regular472 m hm
    refine ⟨hs,hn,?_,?_,?_,?_,?_⟩
    · intro x y
      rw [← swap472,← swap472]
      exact hic x y
    · intro t hdom
      have h := (int472 d t hv hdom _ ht).mp (htf t hdom)
      rw [ht_eq] at h
      refine ⟨h,?_⟩
      have k := hnet t hdom
      rw [net_eq472 d m t hv hdom,net_eq472 d m s hv hs] at k
      exact k
    · rw [net_eq472 d m s hv hs] at hpay
      exact hpay
    · exact (int472 d s hv hs _ hb).mp hbf
    · exact (integrable_Q472 m _).mp ((int472 d s hv hs _ hq).mp hqf)

private theorem value472 (d : ContractData) (m : Menu) (s : ℝ)
    (hd : (model ()).accepts d) (hs : s ∈ domain) :
    (submitted ()).value d (m,s) = (model ()).value d ⟨m,s⟩ := by
  change E472 d s (B472 m) - E472 d s (Q472 m) / 2 - d.infoCost s -
    ((d.emergency-d.salvage) * std472 (quant472 d)) * Real.sqrt (d.noiseVariance + d.priorVariance * (s*s)) -
    net472 d m s =
    (∫ a, a+m.commission a ∂posterior d s) - (∫ a, (m.commission a)^2/2 ∂posterior d s) -
      d.infoCost s - mismatch d * Real.sqrt (d.priorVariance*s^2+d.noiseVariance) - payoff d m s
  rw [exp_eq472 d s hd.1 hs,exp_eq472 d s hd.1 hs,net_eq472 d m s hd.1 hs,integral_div,
    std_eq472,quant_eq472 d hd,add_comm d.noiseVariance]
  simp only [B472,Q472,pow_two,mismatch]

theorem verified : ∀ p : _root_.WholeReference.Parameter, _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p) := by
  intro p
  cases p
  refine PlanGraph.equivalentOfTransfers (a := model ()) (b := submitted ()) rfl ?_ ?_
  · intro d hd x hx
    change Decision at x
    obtain ⟨m,s⟩ := x
    exact ⟨(m,s),(transfer472 d m s hd).mp hx,rfl,value472 d m s hd hx.1⟩
  · intro d hd y hy
    change Menu × ℝ at y
    obtain ⟨m,s⟩ := y
    have h := (transfer472 d m s hd).mpr hy
    exact ⟨⟨m,s⟩,h,rfl,(value472 d m s hd h.1).symm⟩

end

#print axioms verified
