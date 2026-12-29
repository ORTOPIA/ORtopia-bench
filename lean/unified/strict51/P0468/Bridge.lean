import Proof
import Mathlib.Analysis.SpecialFunctions.Exponential
import Link
import Mathlib.MeasureTheory.Integral.Periodic
import Mathlib.Probability.Distributions.Exponential
/-!
P0468. A fully realized two-class counterexample. On the countable
product of circles, normalized Haar probability gives independent uniform
coordinates. Their negative logarithms are independent rate-one gaps.
The duration of job n at server i is half the interval from arrival n
to arrival n+1 of type i. Thus the two clock families need not be
independent of each other. A separate factor supplies independent rewards.
The controller reads arrivals only. No law of paths or moment is assumed.
-/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped ENNReal NNReal BigOperators Topology Classical
noncomputable section
namespace Queue468
set_option autoImplicit false
set_option maxHeartbeats 1600000
abbrev S := ℕ → UnitAddCircle

def whole (G : Type) [TopologicalSpace G] [CompactSpace G] [Nonempty G] :
    TopologicalSpace.PositiveCompacts G :=
  ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

def μ := addHaarMeasure (whole S)
instance : IsProbabilityMeasure μ := ⟨addHaarMeasure_self (K₀:=whole S)⟩
instance : IsAddHaarMeasure μ := by unfold μ; infer_instance
instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

def split : AddHom S (UnitAddCircle × S) :=
  ⟨fun w => (w 0, fun n => w (n+1)), fun _ _ => rfl⟩

lemma splitPreserving : MeasurePreserving split μ (volume.prod μ) := by
  have hm : Measurable split :=
    (measurable_pi_apply 0).prod_mk (measurable_pi_lambda _ (fun n => measurable_pi_apply (n+1)))
  have hs : Function.Surjective split := by
    rintro ⟨a,w⟩
    exact ⟨(fun | 0 => a | n+1 => w n), rfl⟩
  haveI : (μ.map split).IsAddLeftInvariant := isAddLeftInvariant_map split hm hs
  haveI : IsProbabilityMeasure (μ.map split) := isProbabilityMeasure_map hm.aemeasurable
  refine ⟨hm, ?_⟩
  have A : addHaarMeasure (whole (UnitAddCircle × S)) = μ.map split :=
    (addHaarMeasure_eq_iff _ _).mpr (measure_univ (μ:=μ.map split))
  haveI : ((volume : Measure UnitAddCircle).prod μ).IsAddLeftInvariant := by
    refine ⟨fun y => ?_⟩
    exact ((show MeasurePreserving (fun x => y.1 + x) volume volume from
      ⟨measurable_const.add measurable_id, map_add_left_eq_self _ _⟩).prod
      (show MeasurePreserving (fun x => y.2 + x) μ μ from
      ⟨measurable_const.add measurable_id, map_add_left_eq_self _ _⟩)).map_eq
  exact A.symm.trans ((addHaarMeasure_eq_iff _ _).mpr (measure_univ (μ:=volume.prod μ)))

def u (a : UnitAddCircle) : ℝ := (AddCircle.measurableEquivIoc 1 0 a).val
lemma mu : Measurable u := measurable_subtype_coe.comp (AddCircle.measurableEquivIoc 1 0).measurable

lemma uMk (x : ℝ) (h : x ∈ Set.Ioc (0:ℝ) (0+1)) : u (x:UnitAddCircle) = x := by
  let E := AddCircle.measurableEquivIoc 1 0
  exact congrArg Subtype.val (E.apply_symm_apply ⟨x,h⟩)

abbrev ν := expMeasure 1
instance : IsProbabilityMeasure ν := isProbabilityMeasureExponential (by norm_num)

lemma cdf (t : ℝ) :
    ν (Set.Iic t) = ENNReal.ofReal (1 - Real.exp (-t)) := by
  have h : (ν (Set.Iic t)).toReal = if 0 ≤ t then 1 - Real.exp (-t) else 0 := by
    change ((volume.withDensity (exponentialPDF 1)) (Set.Iic t)).toReal = _
    rw [withDensity_apply _ measurableSet_Iic, ← exponentialCDFReal_eq_lintegral (by norm_num),
      exponentialCDFReal_eq (by norm_num), one_mul]
  rw [← ENNReal.ofReal_toReal (measure_ne_top ν (Set.Iic t)),h]
  split_ifs with ht
  · rfl
  · rw [ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos (sub_nonpos.mpr
      (Real.one_le_exp_iff.mpr (by linarith)))]

lemma expVar : MeasurePreserving (fun a => -Real.log (u a)) volume ν := by
  have hm := mu.log.neg
  refine ⟨hm, Measure.ext_of_Iic _ _ (fun t => ?_)⟩
  rw [cdf, Measure.map_apply hm measurableSet_Iic,
    ← (UnitAddCircle.measurePreserving_mk 0).measure_preimage (hm measurableSet_Iic),
    Measure.restrict_apply ((UnitAddCircle.measurePreserving_mk 0).measurable (hm measurableSet_Iic)),
    ← Real.volume_Icc]
  apply congrArg volume
  ext x
  change (-Real.log (u (x:UnitAddCircle)) ≤ t ∧ x ∈ Set.Ioc (0:ℝ) (0+1)) ↔
    Real.exp (-t) ≤ x ∧ x ≤ 1
  constructor
  · rintro ⟨h,hx⟩
    rw [uMk x hx] at h
    exact ⟨(Real.le_log_iff_exp_le hx.1).mp (by linarith), by simpa using hx.2⟩
  · rintro ⟨hx,hu⟩
    have hp : x ∈ Set.Ioc (0:ℝ) (0+1) := ⟨(Real.exp_pos _).trans_le hx,by simpa⟩
    rw [uMk _ hp]
    exact ⟨by linarith [(Real.le_log_iff_exp_le hp.1).mpr hx],hp⟩

abbrev W := ℕ → ℝ
def path (w : S) : W := fun n => -Real.log (u (w n))
lemma pathMeas : Measurable path := measurable_pi_lambda _ fun n =>
  expVar.measurable.comp (measurable_pi_apply n)

def ρ : Measure W := μ.map path
instance : IsProbabilityMeasure ρ := isProbabilityMeasure_map pathMeas.aemeasurable

def cons (x : ℝ × W) : W := fun | 0 => x.1 | n+1 => x.2 n
lemma consMeas : Measurable cons := by
  apply measurable_pi_lambda
  rintro (_|n)
  · exact measurable_fst
  · exact (measurable_pi_apply n).comp measurable_snd

lemma iid : MeasurePreserving cons (ν.prod ρ) ρ := by
  have hh := (expVar.prod (show MeasurePreserving path μ ρ from ⟨pathMeas,rfl⟩)).comp splitPreserving
  refine ⟨consMeas,?_⟩
  rw [← hh.map_eq, Measure.map_map consMeas hh.measurable]
  have he : cons ∘ Prod.map (fun a => -Real.log (u a)) path ∘ split = path := by
    funext w n
    cases n <;> rfl
  rw [he]; rfl

lemma surv (t : ℝ) (ht : 0 ≤ t) :
    ν (Set.Ioi t) = ENNReal.ofReal (Real.exp (-t)) := by
  rw [← Set.compl_Iic,measure_compl measurableSet_Iic (measure_ne_top _ _),
    measure_univ,cdf]
  rw [← ENNReal.ofReal_one,← ENNReal.ofReal_sub _ (by
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))),sub_sub_cancel]

lemma memory (t : ℝ) (ht : 0 ≤ t) :
    MeasurePreserving (fun x : ℝ => x - t)
      (ν.restrict (Set.Ioi t)) (ENNReal.ofReal (Real.exp (-t)) • ν) := by
  have hm : Measurable (fun x : ℝ => x - t) := measurable_id.sub measurable_const
  refine ⟨hm, Measure.ext_of_Iic _ _ (fun x => ?_)⟩
  rw [Measure.map_apply hm measurableSet_Iic,Measure.restrict_apply (hm measurableSet_Iic),
    Measure.smul_apply, smul_eq_mul,cdf]
  have he : (fun u => u-t) ⁻¹' Set.Iic x ∩ Set.Ioi t = Set.Ioc t (x+t) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioi, Set.mem_Ioc,
      sub_le_iff_le_add, and_comm]
  by_cases hx : 0 ≤ x
  · rw [he, ← Set.Iic_diff_Iic,measure_diff (Set.Iic_subset_Iic.mpr (by linarith))
      measurableSet_Iic (measure_ne_top _ _)]
    rw [cdf,cdf,← ENNReal.ofReal_sub _ (sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (by linarith))),← ENNReal.ofReal_mul (Real.exp_pos _).le,
      neg_add,Real.exp_add]
    congr 1
    ring
  · rw [he,Set.Ioc_eq_empty_of_le (by linarith),measure_empty,
      ENNReal.ofReal_of_nonpos (sub_nonpos.mpr
      (Real.one_le_exp_iff.mpr (by linarith))),mul_zero]

def tail (w : W) : W := fun n => w (n+1)
lemma tailMeas : Measurable tail := measurable_pi_lambda _ (fun n => measurable_pi_apply (n+1))

def shift (t : ℝ) (w : W) : W := cons (w 0 - t,tail w)

def renew (B : Set W) : ℕ → ℝ → Set W
 | 0,t => {w | t < w 0 ∧ shift t w ∈ B}
 | n+1,t => {w | w 0 ≤ t ∧ tail w ∈ renew B n (t-w 0)}

lemma renewMeas {B : Set W} (hB : MeasurableSet B) (n : ℕ) {X : Type}
    [MeasurableSpace X] {t : X → ℝ} {w : X → W} (ht : Measurable t) (hw : Measurable w) :
    MeasurableSet {a | w a ∈ renew B n (t a)} := by
  induction n generalizing t w with
  | zero =>
    simp only [renew,Set.mem_setOf_eq]
    exact (measurableSet_lt ht ((measurable_pi_apply 0).comp hw)).inter
      ((consMeas.comp ((((measurable_pi_apply 0).comp hw).sub ht).prod_mk
        (tailMeas.comp hw))) hB)
  | succ n ih =>
    simp only [renew,Set.mem_setOf_eq]
    exact (measurableSet_le ((measurable_pi_apply 0).comp hw) ht).inter
      (ih (ht.sub ((measurable_pi_apply 0).comp hw)) (tailMeas.comp hw))

lemma renewSet {B : Set W} (hB : MeasurableSet B) (n : ℕ) (t : ℝ) :
    MeasurableSet (renew B n t) := renewMeas hB n measurable_const measurable_id

lemma renewZero {B : Set W} (hB : MeasurableSet B) {t : ℝ} (ht : 0 ≤ t) :
    ρ (renew B 0 t) = ENNReal.ofReal (Real.exp (-t)) * ρ B := by
  have h := ((memory t ht).prod (MeasurePreserving.id ρ)).measure_preimage (consMeas hB)
  rw [Measure.restrict_prod_eq_prod_univ, Measure.restrict_apply
    (((memory t ht).prod (MeasurePreserving.id ρ)).measurable (consMeas hB))] at h
  rw [← iid.measure_preimage (renewSet hB 0 t)]
  have hset : cons ⁻¹' renew B 0 t = (Prod.map (fun x => x-t) (id : W → W)) ⁻¹' (cons ⁻¹' B) ∩
      Set.Ioi t ×ˢ Set.univ := by
    ext x
    change (t < x.1 ∧ cons (x.1-t,x.2) ∈ B) ↔
      cons (x.1-t,x.2) ∈ B ∧ t < x.1 ∧ True
    tauto
  rw [hset,h, Measure.prod_apply (consMeas hB),lintegral_smul_measure,
    ← Measure.prod_apply (consMeas hB),iid.measure_preimage hB]

open Joint468
lemma renewLaw {B : Set W} (hB : MeasurableSet B) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ρ (renew B n t) = ENNReal.ofReal (mass t n) * ρ B := by
  induction n generalizing t with
  | zero => simpa [mass] using renewZero hB ht
  | succ n ih =>
    let E := cons ⁻¹' renew B (n+1) t
    have hm : MeasurableSet E := consMeas (renewSet hB _ _)
    let f (x : ℝ) := Real.exp (-t) * (t-x)^n / n.factorial
    have hc : Continuous f := by dsimp only [f]; exact (continuous_const.mul ((continuous_const.sub continuous_id).pow n)).div_const _
    have hp : 0 ≤ᶠ[ae (volume.restrict (Set.Icc 0 t))] f := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      have := sub_nonneg.mpr hx.2
      dsimp only [f]
      positivity
    have hi : (∫ x in Set.Icc 0 t, f x) = mass t (n+1) := by
      dsimp only [f]
      rw [integral_Icc_eq_integral_Ioc, integral_div,
        ← intervalIntegral.integral_of_le ht, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left (fun x => x^n) t, _root_.sub_self,sub_zero,
        integral_pow]
      simp only [mass,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
        zero_pow (show n+1 ≠ 0 by omega),sub_zero]
      rw [div_mul_eq_div_div]
      ring
    rw [← iid.measure_preimage (renewSet hB (n+1) t),Measure.prod_apply hm]
    have md : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal 1).ennreal_ofReal
    rw [show ν = volume.withDensity (exponentialPDF 1) from rfl,
      lintegral_withDensity_eq_lintegral_mul volume md (measurable_measure_prod_mk_left hm),
      ← hi,ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Icc hp,
      ← lintegral_mul_const _ hc.measurable.ennreal_ofReal,
      ← lintegral_indicator _ measurableSet_Icc]
    apply lintegral_congr
    intro x
    rw [Pi.mul_apply]
    by_cases hx : x ∈ Set.Icc (0:ℝ) t
    · rw [Set.indicator_of_mem hx, exponentialPDF_of_nonneg hx.1]
      have he : Prod.mk x ⁻¹' E = renew B n (t-x) := by
        ext w
        change (x ≤ t ∧ w ∈ renew B n (t-x)) ↔ _
        exact and_iff_right hx.2
      rw [he,ih (sub_nonneg.mpr hx.2), ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity)]
      have hx' : -x + -(t-x) = -t := by ring
      simp only [f,mass,one_mul,← mul_div_assoc,← mul_assoc,← Real.exp_add,hx']
    · rw [Set.indicator_of_not_mem hx]
      by_cases h : x < 0
      · rw [exponentialPDF_of_neg h,zero_mul]
      · have hx' : t < x := lt_of_not_ge (fun hxt => hx ⟨le_of_not_gt h,hxt⟩)
        have he : Prod.mk x ⁻¹' E = ∅ := by
          ext w
          change (x ≤ t ∧ w ∈ renew B n (t-x)) ↔ False
          simp only [not_le.mpr hx',false_and]
        rw [he,measure_empty,mul_zero]

lemma pos : ∀ᵐ w ∂ρ, ∀ n, 0 < w n := by
  apply ae_all_iff.mpr
  intro n
  have go : ρ {w | w n ≤ 0} = 0 := by
    induction n with
    | zero =>
      rw [← iid.measure_preimage (measurableSet_le (measurable_pi_apply _) measurable_const)]
      have he : cons ⁻¹' {w | w 0 ≤ 0} = (Set.Iic (0:ℝ) ×ˢ Set.univ) := by
        ext w
        change w.1 ≤ 0 ↔ w.1 ≤ 0 ∧ True
        tauto
      rw [he, Measure.prod_prod,cdf]
      simp
    | succ n ih =>
      rw [← iid.measure_preimage (measurableSet_le (measurable_pi_apply _) measurable_const)]
      have he : cons ⁻¹' {w | w (n+1) ≤ 0} = (Set.univ ×ˢ {w : W | w n ≤ 0}) := by
        ext w
        change w.2 n ≤ 0 ↔ True ∧ w.2 n ≤ 0
        tauto
      rw [he, Measure.prod_prod,ih,mul_zero]
  simpa [ae_iff] using go

lemma rdisj (B : Set W) (t : ℝ) : Pairwise (fun i j => Disjoint (renew B i t) (renew B j t)) := by
  intro i
  induction i generalizing t with
  | zero =>
    rintro (_|j) h
    · exact False.elim (h rfl)
    · exact Set.disjoint_left.mpr (fun _ h1 h2 => not_lt.mpr h2.1 h1.1)
  | succ i ih =>
    rintro (_|j) h
    · exact Set.disjoint_left.mpr (fun _ h1 h2 => not_lt.mpr h1.1 h2.1)
    · exact Set.disjoint_left.mpr (fun w h1 h2 =>
        Set.disjoint_left.mp (ih (t-w 0) (fun hij => h (congrArg Nat.succ hij))) h1.2 h2.2)

def arr : ℕ → W → ℝ
  | 0,_ => 0
  | n+1,w => w 0 + arr n (tail w)
def after : ℕ → ℝ → W → W
  | 0,t,w => shift t w
  | n+1,t,w => after n (t-w 0) (tail w)
lemma arrNext (n : ℕ) (w : W) : arr (n+1) w = arr n w + w n := by
  induction n generalizing w with
  | zero => simp [arr]
  | succ n ih =>
    change w 0 + arr (n+1) (tail w) = (w 0 + arr n (tail w)) + tail w n
    rw [ih,add_assoc]
lemma arrMeas (n : ℕ) : Measurable (arr n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact (measurable_pi_apply 0).add (ih.comp tailMeas)
def Pos (w : W) := ∀ i, 0 < w i
lemma posTail {w : W} (h : Pos w) : Pos (tail w) := fun n => h (n+1)
lemma monoArr {w : W} (h : Pos w) : StrictMono (fun n => arr n w) :=
  strictMono_nat_of_lt_succ fun n => by simp only [arrNext,lt_add_iff_pos_right,h n]
lemma arrNonneg {w : W} (h : Pos w) (n : ℕ) : 0 ≤ arr n w :=
  (monoArr h).monotone (Nat.zero_le n)
lemma rIff {n : ℕ} {t : ℝ} {B : Set W} {w : W} (hw : Pos w) (ht : 0 ≤ t) :
    w ∈ renew B n t ↔ arr n w ≤ t ∧ t < arr (n+1) w ∧ after n t w ∈ B := by
  induction n generalizing t w with
  | zero => simp [renew, arr, ht, after]
  | succ n ih =>
    change (w 0 ≤ t ∧ tail w ∈ renew B n (t-w 0)) ↔
      w 0 + arr n (tail w) ≤ t ∧ t < w 0 + arr (n+1) (tail w) ∧ after n (t-w 0) (tail w) ∈ B
    by_cases h : w 0 ≤ t
    · rw [ih (posTail hw) (sub_nonneg.mpr h), and_iff_right h,
        le_sub_iff_add_le,sub_lt_iff_lt_add,add_comm (arr n _),add_comm (arr (n+1) _)]
    · have := arrNonneg (posTail hw) n
      simp [h,show ¬ w 0 + arr n (tail w) ≤ t from by linarith]
lemma afterArr (n k : ℕ) (t : ℝ) (w : W) :
    arr (k+1) (after n t w) = arr (n+k+1) w - t := by
  induction n generalizing t w with
  | zero =>
    change (w 0 - t) + arr k (tail w) = _
    rw [zero_add,arr]
    ring
  | succ n ih =>
    rw [after,ih,Nat.succ_add]
    change arr (n+k+1) (tail w) - (t-w 0) = w 0 + arr (n+k+1) (tail w) - t
    ring

def Good (w : W) : Prop := Pos w ∧ ∀ t, ∃ n, t < arr (n+1) w

def ct (t : ℝ) (w : W) : ℕ :=
  if h : ∃ n, t < arr (n+1) w then Nat.find h else 0

lemma countIff {w : W} (hw : Good w) (t : ℝ) (k : ℕ) :
    k < ct t w ↔ arr (k+1) w ≤ t := by
  rw [ct,dif_pos (hw.2 t)]
  constructor
  · intro h
    exact le_of_not_gt (Nat.find_min (hw.2 t) h)
  · intro h
    by_contra! he
    exact (not_le.mpr (Nat.find_spec (hw.2 t))) (((monoArr hw.1).monotone
      (Nat.succ_le_succ he)).trans h)

lemma ctMeas (t : ℝ) : Measurable (ct t) := by
  have h (n : ℕ) : MeasurableSet {w | t < arr (n+1) w} :=
    measurableSet_lt measurable_const (arrMeas _)
  have he : MeasurableSet {w | ∃ n, t < arr (n+1) w} := by
    simp_rw [Set.setOf_exists]
    exact MeasurableSet.iUnion h
  apply measurable_to_countable'
  intro n
  have hset : {w | ct t w = n} = ({w | t < arr (n+1) w} ∩
      ⋂ k, ⋂ _ : k < n, {w | t < arr (k+1) w}ᶜ) ∪
      ({w | ∃ k, t < arr (k+1) w}ᶜ ∩ {w | (0:ℕ) = n}) := by
    ext w
    simp only [ct,Set.mem_setOf_eq,Set.mem_union,Set.mem_inter_iff,Set.mem_iInter,Set.mem_compl_iff]
    split_ifs with hh
    · simp [Nat.find_eq_iff, hh]
    · simp [hh,show ¬t < arr (n+1) w from fun h' => hh ⟨n,h'⟩]
  change MeasurableSet {w | ct t w = n}
  rw [hset]
  exact ((h n).inter (MeasurableSet.iInter (fun k => MeasurableSet.iInter (fun _ =>
    (h k).compl)))).union (he.compl.inter (by by_cases hh : (0:ℕ) = n <;> simp [hh]))

lemma runMass {B : Set W} (hB : MeasurableSet B) {t : ℝ} (ht : 0 ≤ t) :
    ρ (⋃ n, renew B n t) = ρ B := by
  rw [measure_iUnion (rdisj B t) (fun n => renewSet hB n t)]
  simp_rw [fun n => renewLaw hB n ht]
  rw [ENNReal.tsum_mul_right]
  have hs : HasSum (mass t) 1 := by
    have he : HasSum (fun n : ℕ => t^n / (n.factorial : ℝ)) (Real.exp t) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp ℝ t
    have hh := he.mul_left (Real.exp (-t))
    rw [← Real.exp_add,show -t+t = 0 by ring,Real.exp_zero] at hh
    change HasSum (fun n => Real.exp (-t) * t^n / (n.factorial:ℝ)) 1
    simpa only [mul_div_assoc] using hh
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by unfold mass; positivity) hs.summable,
    hs.tsum_eq,ENNReal.ofReal_one,one_mul]

lemma good : ∀ᵐ w ∂ρ, Good w := by
  have h : ∀ᵐ w ∂ρ, ∀ m : ℕ, w ∈ ⋃ n, renew Set.univ n (m:ℝ) := by
    apply ae_all_iff.mpr
    intro m
    rw [ae_iff]
    change ρ (⋃ n, renew Set.univ n (m:ℝ))ᶜ = 0
    rw [prob_compl_eq_one_sub (MeasurableSet.iUnion (fun n => renewSet MeasurableSet.univ _ _)),
      runMass MeasurableSet.univ (Nat.cast_nonneg m),measure_univ,tsub_self]
  filter_upwards [h,pos] with w hw hp
  refine ⟨hp,fun t => ?_⟩
  obtain ⟨m,hm⟩ := exists_nat_gt t
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp (hw m)
  exact ⟨n, hm.trans ((rIff hp (Nat.cast_nonneg m)).mp hn).2.1⟩

lemma rEq {B : Set W} {n : ℕ} {t : ℝ} {w : W} (hw : Good w) (ht : 0 ≤ t) :
    w ∈ renew B n t ↔ ct t w = n ∧ after n t w ∈ B := by
  have h : arr n w ≤ t ↔ n ≤ ct t w := by
    cases n with
    | zero => simp [arr,ht]
    | succ k => exact (countIff hw t k).symm
  rw [rIff hw.1 ht,h,← not_le,← countIff hw]
  simp only [not_lt,← and_assoc,← le_antisymm_iff,eq_comm]

lemma afterGood {w : W} (hw : Good w) (t : ℝ) :
    Good (after (ct t w) t w) := by
  constructor
  · intro i
    cases i with
    | zero =>
      have h : t < arr (ct t w + 1) w := by rw [← not_le,← countIff hw]; simp
      have g := afterArr (ct t w) 0 t w
      rw [arrNext 0,arr,zero_add] at g
      rw [g]
      exact sub_pos.mpr h
    | succ i =>
      have h := afterArr (ct t w) (i+1) t w
      rw [arrNext (i+1),afterArr,← Nat.add_assoc (ct t w) i 1,arrNext (ct t w+i+1)] at h
      linarith [hw.1 (ct t w+i+1)]
  · intro s
    obtain ⟨k,hk⟩ := hw.2 (s+t)
    have hh : arr (k+1) w ≤ arr (ct t w+k+1) w := (monoArr hw.1).monotone (by omega)
    exact ⟨k, by rw [afterArr];linarith⟩

lemma ctAdd {w : W} (hw : Good w) (t s : ℝ) (hs : t ≤ s) :
    ct s w = ct t w + ct (s-t) (after (ct t w) t w) := by
  have hts : ct t w ≤ ct s w := by
    by_contra! h
    exact lt_irrefl _ ((countIff hw s _).mpr (((countIff hw t _).mp h).trans hs))
  have hh (k : ℕ) : k < ct (s-t) (after (ct t w) t w) ↔ ct t w + k < ct s w := by
    rw [countIff (afterGood hw t),afterArr,countIff hw, sub_le_sub_iff_right]
  specialize hh (ct (s-t) (after (ct t w) t w))
  have hh' := (countIff (afterGood hw t) (s-t) (ct s w - ct t w))
  rw [afterArr,Nat.add_sub_of_le hts, sub_le_sub_iff_right, ← countIff hw] at hh'
  omega

open LearningQueues.JointInput

variable {m : ℕ} (a : Fin m → Window q468_network)
def block (s : Finset (Fin m)) (u : ℝ) : Set W :=
  {w | ∀ i ∈ s, ct ((a i).right-u) w - ct ((a i).left-u) w = (a i).k}

lemma bMeas (s : Finset (Fin m)) (u : ℝ) : MeasurableSet (block a s u) := by
  simp only [block,Set.setOf_forall]
  exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun _ =>
    (show Measurable (fun w => ct ((a i).right-u) w - ct ((a i).left-u) w) from
      (ctMeas _).sub (ctMeas _)) (measurableSet_singleton _)))

lemma bShift {s : Finset (Fin m)} {u v : ℝ} (h : ∀ i ∈ s, v ≤ (a i).left)
    {w : W} (hw : Good w) : w ∈ block a s u ↔ after (ct (v-u) w) (v-u) w ∈ block a s v := by
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  have hi' := h i hi
  rw [ctAdd hw (v-u) ((a i).right-u) (sub_le_sub_right (hi'.trans (a i).ordered) u),
      ctAdd hw (v-u) ((a i).left-u) (sub_le_sub_right hi' u),
      sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,Nat.add_sub_add_left]

variable {m : ℕ} (a : Fin m → Window q468_network)

lemma bLaw (s : Finset (Fin m)) (u : ℝ) (h : ∀ i ∈ s, u ≤ (a i).left)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (a i).right ≤ (a j).left ∨ (a j).right ≤ (a i).left) :
    ρ (block a s u) = ∏ i ∈ s, ENNReal.ofReal (poissonMass q468_data (a i)) := by
  induction s using Finset.strongInductionOn generalizing u with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image s (fun i => (a i).right) hs
      let T := s.erase i
      have hs' : T ⊂ s := Finset.erase_ssubset hi
      have hT : ∀ j ∈ T, ∀ k ∈ T, j ≠ k → (a j).right ≤ (a k).left ∨ (a k).right ≤ (a j).left :=
        fun j hj k hk => hd j (hs'.1 hj) k (hs'.1 hk)
      have he : block a s u = {w | ct ((a i).right-u) w - ct ((a i).left-u) w = (a i).k} ∩
          block a T u := by
        ext w
        simp only [block,Set.mem_inter_iff,Set.mem_setOf_eq]
        constructor
        · intro hh
          exact ⟨hh i hi,fun j hj => hh j (hs'.1 hj)⟩
        · rintro ⟨hh,hr⟩ j hj
          by_cases hj' : j = i
          · subst j; exact hh
          · exact hr j (Finset.mem_erase.mpr ⟨hj',hj⟩)
      rw [he,← Finset.mul_prod_erase s _ hi]
      by_cases hz : (a i).right = (a i).left
      · have hrest := ih T hs' u (fun j hj => h j (hs'.1 hj)) hT
        by_cases hk : (a i).k = 0
        · rw [← hrest]; simp [hz,hk,poissonMass]
        · simp [hz,hk,poissonMass,zero_pow hk,Ne.symm hk]
      · have hlt := lt_of_le_of_ne (a i).ordered (Ne.symm hz)
        have hv : ∀ j ∈ T, (a i).right ≤ (a j).left := by
          intro j hj
          have hj' := hs'.1 hj
          exact (hd i hi j hj' (Ne.symm (Finset.mem_erase.mp hj).1)).resolve_right
            (not_le.mpr (hlt.trans_le (hmin j hj')))
        let B := renew (block a T (a i).right) (a i).k ((a i).right - (a i).left)
        rw [← ih T hs' _ hv hT]
        have hm : MeasurableSet B := renewSet (bMeas _ _ _) _ _
        have he' : ρ (⋃ n, renew B n ((a i).left-u)) =
            ENNReal.ofReal (poissonMass q468_data (a i)) * ρ (block a T (a i).right) := by
          rw [runMass hm (sub_nonneg.mpr (h i hi))]
          dsimp only [B]
          rw [renewLaw (bMeas _ _ _) _ (sub_nonneg.mpr hlt.le)]
          simp [mass,poissonMass,q468_data]
        rw [← he']
        apply measure_congr
        filter_upwards [good] with w hw
        apply propext
        change (ct ((a i).right-u) w - ct ((a i).left-u) w = (a i).k ∧ w ∈ block a T u) ↔
          w ∈ ⋃ n, renew B n ((a i).left-u)
        simp only [Set.mem_iUnion,
          rEq hw (sub_nonneg.mpr (h i hi)),exists_eq_left,exists_eq_right]
        have helim {x : ℕ} {P : ℕ → Prop} : (∃ y, x = y ∧ P y) ↔ P x := by
          exact ⟨fun ⟨_,h,hp⟩ => h.symm ▸ hp, fun hh => ⟨x,rfl,hh⟩⟩
        rw [helim]
        dsimp only [B]
        have hww := afterGood hw ((a i).left-u)
        rw [rEq hww (sub_nonneg.mpr hlt.le),
          bShift a (fun j hj => hlt.le.trans (hv j hj)) hw,bShift a hv hww,
          ctAdd hw ((a i).left-u) ((a i).right-u) (sub_le_sub_right hlt.le u),
          sub_sub_sub_cancel_right,Nat.add_sub_cancel_left]
        exact and_congr_right (fun hh => by rw [hh])
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; simp [block]

variable {G I : Type} [TopologicalSpace G] [AddGroup G] [TopologicalAddGroup G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableAdd G]
    [Fintype I]
lemma finiteHaar (η : Measure G) [η.IsAddLeftInvariant] [IsProbabilityMeasure η]
    (f : AddHom G (I → UnitAddCircle)) (hm : Measurable f) (hs : Function.Surjective f)
    (p : I → Set UnitAddCircle) (hp : ∀ i, MeasurableSet (p i)) :
    η {w | ∀ i, f w i ∈ p i} = ∏ i, volume (p i) := by
  haveI : (η.map f).IsAddLeftInvariant := isAddLeftInvariant_map f hm hs
  haveI : IsProbabilityMeasure (η.map f) := isProbabilityMeasure_map hm.aemeasurable
  let γ := Measure.pi (fun _ : I => (volume : Measure UnitAddCircle))
  have he : η.map f = γ :=
    ((addHaarMeasure_eq_iff (whole (I → UnitAddCircle)) _).mpr
      (measure_univ (μ:=η.map f))).symm.trans
      ((addHaarMeasure_eq_iff _ _).mpr (measure_univ (μ:=γ)))
  have he' : {w | ∀ i, f w i ∈ p i} = f ⁻¹' (Set.univ.pi p) := by
    ext w; simp [Set.mem_pi]
  rw [he',← Measure.map_apply hm (MeasurableSet.univ_pi hp),he, Measure.pi_pi]

abbrev Clocks := Mark → S
def claw : Measure Clocks := Measure.pi (fun _ => μ)
instance : IsProbabilityMeasure claw := by unfold claw; infer_instance
instance : claw.IsAddLeftInvariant := by unfold claw; infer_instance

abbrev Ω := Clocks × S
def M : Measure Ω := claw.prod μ
instance : IsProbabilityMeasure M := inferInstanceAs (IsProbabilityMeasure (claw.prod μ))
def wof (i : Mark) (z : Ω) : W := path (z.1 i)
lemma wmeas (i : Mark) : Measurable (wof i) :=
  pathMeas.comp ((measurable_pi_apply i).comp measurable_fst)
lemma allgood : ∀ᵐ z ∂M, ∀ i, Good (wof i z) := by
  have hf : MeasurePreserving Prod.fst M claw := ⟨measurable_fst, by
    rw [M,Measure.map_fst_prod,measure_univ,one_smul]⟩
  apply ae_all_iff.mpr
  intro i
  apply hf.quasiMeasurePreserving.ae (p:=fun z => Good (path (z i)))
  rw [ae_iff]
  have h := ((show MeasurePreserving path μ ρ from ⟨pathMeas,rfl⟩).quasiMeasurePreserving.ae good)
  rw [ae_iff] at h
  exact Measure.pi_eval_preimage_null (fun _ : Mark => μ) (i:=i) h

lemma inc (ha : ∀ k l, k ≠ l → apart (a k) (a l)) :
    M {z | ∀ i, ct (a i).right (wof (a i).typ z) - ct (a i).left (wof (a i).typ z) = (a i).k} =
      ENNReal.ofReal (∏ i, poissonMass q468_data (a i)) := by
  let T (j : Mark) := Finset.univ.filter (fun i => (a i).typ = j)
  let B (j : Mark) := path ⁻¹' block a (T j) 0
  have he : {z | ∀ i, ct (a i).right (wof (a i).typ z) - ct (a i).left (wof (a i).typ z) = (a i).k} =
      (Set.univ.pi B) ×ˢ Set.univ := by
    ext z
    simp only [Set.mem_prod,Set.mem_univ,and_true,Set.mem_pi,forall_true_left,Set.mem_setOf_eq,
      B,Set.mem_preimage,block,T,Finset.mem_filter,Finset.mem_univ,true_and,sub_zero,wof]
    constructor
    · rintro h j i rfl;exact h i
    · exact fun h i => h _ i rfl
  rw [he,show M = claw.prod μ from rfl,Measure.prod_prod,measure_univ,mul_one,
    show claw = Measure.pi (fun _ => μ) from rfl,Measure.pi_pi,
    ENNReal.ofReal_prod_of_nonneg,
    ← Finset.prod_fiberwise Finset.univ (fun i => (a i).typ)]
  · apply Finset.prod_congr rfl
    intro j _
    dsimp only [B]
    rw [← Measure.map_apply pathMeas (bMeas _ _ _)]
    apply bLaw a (T j) 0 (fun i _ => (a i).left_nonneg)
    intro i hi k hk hn
    exact (ha i k hn).resolve_left (not_not.mpr
      ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hk).2.symm))
  · intro i _
    have := sub_nonneg.mpr (a i).ordered
    simp only [poissonMass, q468_data, one_mul]; positivity

lemma survival (idx : Fin m → Mark × ℕ) (hinj : Function.Injective idx)
    (v : Fin m → ℝ) (hv : ∀ i, 0 ≤ v i) :
    M {z | ∀ i, v i < wof (idx i).1 z ((idx i).2 + 1) / 2} =
      ENNReal.ofReal (∏ i, Real.exp (-(2 * v i))) := by
  let f : AddHom Clocks (Fin m → UnitAddCircle) :=
    ⟨fun w i => w (idx i).1 ((idx i).2+1), fun _ _ => rfl⟩
  have hm : Measurable f := measurable_pi_lambda _ (fun i =>
    (measurable_pi_apply ((idx i).2+1)).comp (measurable_pi_apply (idx i).1))
  have hs : Function.Surjective f := by
    intro g
    refine ⟨fun j n => Function.extend idx g 0 (j,n-1), ?_⟩
    funext i
    exact hinj.extend_apply g 0 i
  let p (i : Fin m) := (fun a => -Real.log (u a)) ⁻¹' Set.Ioi (2*v i)
  have hp (i : Fin m) : MeasurableSet (p i) := expVar.measurable measurableSet_Ioi
  have he : {z | ∀ i, v i < wof (idx i).1 z ((idx i).2 + 1) / 2} =
      {w | ∀ i, f w i ∈ p i} ×ˢ Set.univ := by
    ext z
    simp only [Set.mem_prod,Set.mem_univ,and_true,Set.mem_setOf_eq,p,Set.mem_preimage,
      Set.mem_Ioi,lt_div_iff (by norm_num : (0:ℝ)<2),mul_comm _ (2:ℝ)]
    rfl
  rw [he,show M = claw.prod μ from rfl,Measure.prod_prod,measure_univ,mul_one,
    finiteHaar claw f hm hs p hp,ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
  apply Finset.prod_congr rfl
  intro i _
  exact (expVar.measure_preimage measurableSet_Ioi).trans
    (surv (2*v i) (mul_nonneg (by norm_num) (hv i)))

def X : Process q468_data Ω where
  law := M
  probability := inferInstance
  rates := by intro i; norm_num [q468_data]
  count i t z := ct t (wof i z)
  arrival i n z := arr (n+1) (wof i z)
  duration i n z := wof i z (n+1) / 2
  countMeas i t := (ctMeas t).comp (wmeas i)
  arrivalMeas i n := (arrMeas _).comp (wmeas i)
  durationMeas i n := ((measurable_pi_apply _).comp (wmeas i)).div_const _
  paths := by
    filter_upwards [allgood] with z hz
    intro i
    have ha := monoArr (hz i).1
    refine ⟨?_,fun n => ⟨ha (show 0 < n+1 by omega),ha (show n+1 < n+1+1 by omega)⟩,
      fun n => div_pos ((hz i).1 (n+1)) (by norm_num),fun t _ => countIff (hz i) t⟩
    by_contra! h
    have H := (countIff (hz i) 0 0).mp (Nat.pos_of_ne_zero h)
    exact not_lt.mpr H (ha (show 0 < 1 by decide))
  increments _ a := inc a
  survival _ idx := survival idx

lemma uProb {t : ℝ} (ht : t ≤ 1) :
    volume {a | u a ≤ t} = ENNReal.ofReal t := by
  rw [← (UnitAddCircle.measurePreserving_mk 0).measure_preimage (measurableSet_le mu measurable_const),
    Measure.restrict_apply ((UnitAddCircle.measurePreserving_mk 0).measurable
      (measurableSet_le mu measurable_const))]
  have he : (QuotientAddGroup.mk : ℝ → UnitAddCircle) ⁻¹' {a | u a ≤ t} ∩
      Set.Ioc 0 (0+1) = Set.Ioc 0 t := by
    ext x
    change (u (x:UnitAddCircle) ≤ t ∧ x ∈ Set.Ioc 0 (0+1)) ↔ 0 < x ∧ x ≤ t
    constructor
    · rintro ⟨h,hx⟩
      exact ⟨hx.1, by rwa [uMk _ hx] at h⟩
    · rintro ⟨hx,h⟩
      have h' : x ∈ Set.Ioc 0 (0+1) := ⟨hx, by linarith⟩
      exact ⟨by rwa [uMk _ h'],h'⟩
  rw [he,Real.volume_Ioc,sub_zero]

abbrev Key := WholeReference.Key (q468_parameter Ω)
def e : Env Ω where
  process := X
  seed := fun _ => 0
  payoff := fun k z => decide (u (z.2 (Encodable.encode k)) ≤ q468_theta k.1 k.2.1)

def wins (F : Finset Key) := {s : S | ∀ k ∈ F, u (s (Encodable.encode k)) ≤ q468_theta k.1 k.2.1}

lemma winProb (F : Finset Key) :
    μ (wins F) = ∏ k ∈ F, ENNReal.ofReal (q468_theta k.1 k.2.1) := by
  let f : AddHom S (F → UnitAddCircle) := ⟨fun w k => w (Encodable.encode k.val), fun _ _ => rfl⟩
  have hm : Measurable f := measurable_pi_lambda _ fun k => measurable_pi_apply _
  have hs : Function.Surjective f :=
    (show Function.Injective (fun k : F => Encodable.encode k.val) from
      Encodable.encode_injective.comp Subtype.val_injective).surjective_comp_right
  let p (k : F) := {a | u a ≤ q468_theta k.val.1 k.val.2.1}
  have he : wins F = {w | ∀ k : F, f w k ∈ p k} := by
    ext w
    simp only [wins,Set.mem_setOf_eq,p,Subtype.forall];rfl
  rw [he,finiteHaar μ f hm hs p (fun _ => measurableSet_le mu measurable_const),
    ← Finset.prod_attach F]
  apply Finset.prod_congr rfl
  intro k _
  exact uProb (by unfold q468_theta; split <;> split <;> norm_num)

lemma valid : WholeReference.validNoise e := by
  refine ⟨measurable_const, ?_, ?_⟩
  · intro k
    simp only [e,decide_eq_true_eq]
    exact measurableSet_le (mu.comp ((measurable_pi_apply _).comp measurable_snd)) measurable_const
  intro A hA B hB F
  let C := {w : Clocks | WholeReference.pathsOf e (w,0) ∈ A}
  have hp : M {z | WholeReference.pathsOf e z ∈ A} = claw C := by
    have he : {z | WholeReference.pathsOf e z ∈ A} = C ×ˢ Set.univ := by
      ext z
      exact (and_iff_left trivial).symm
    exact (congrArg M he).trans (by rw [M,Measure.prod_prod,measure_univ,mul_one])
  change M _ = M _ * M _ * ∏ k ∈ F, ENNReal.ofReal (q468_theta k.1 k.2.1)

  by_cases hb : (0:ℝ) ∈ B
  · have he : {z | WholeReference.pathsOf e z ∈ A ∧ e.seed z ∈ B ∧
        ∀ k ∈ F, e.payoff k z = true} = C ×ˢ wins F := by
      ext z
      simp only [Set.mem_prod,Set.mem_setOf_eq,e,decide_eq_true_eq,hb,true_and,wins]
      rfl
    have hu : {z | e.seed z ∈ B} = Set.univ := Set.eq_univ_of_forall (fun _ => hb)
    apply (congrArg M he).trans
    apply Eq.trans _ (congrArg (fun x => x * M {z | e.seed z ∈ B} * _) hp.symm)
    apply Eq.trans _ (congrArg (fun x => claw C * M x * _) hu.symm)
    dsimp only
    rw [measure_univ,mul_one,M,Measure.prod_prod,winProb]
  · simp [e,hb]

def busy (t : ℝ) : Set W := {w | ∃ k, arr (k+1) w ≤ t ∧ t < arr (k+1) w + w (k+1)/2}
lemma busyMeas (t : ℝ) : MeasurableSet (busy t) := by
  simp only [busy,Set.setOf_exists]
  apply MeasurableSet.iUnion
  intro k
  exact (measurableSet_le (arrMeas _) measurable_const).inter
    (measurableSet_lt measurable_const ((arrMeas _).add ((measurable_pi_apply _).div_const _)))

lemma busyMono : Monotone (fun t => ρ (busy t)) := by
  intro s t hst
  have hr := runMass (busyMeas s) (sub_nonneg.mpr hst)
  dsimp only
  rw [← hr]
  apply measure_mono_ae
  filter_upwards [good] with w hw
  intro hw'
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hw'
  obtain ⟨_,_,k,hk,hk'⟩ := (rIff hw.1 (sub_nonneg.mpr hst)).mp hn
  rw [afterArr] at hk hk'
  refine ⟨n+k,by linarith,?_⟩
  have hh := afterArr n (k+1) (t-s) w
  rw [arrNext (k+1),afterArr,← Nat.add_assoc n k 1,arrNext (n+k+1)] at hh
  linarith

def bmass (t : ℝ) := (ρ (busy t)).toReal

lemma bLimit : Filter.Tendsto bmass Filter.atTop (𝓝 (⨆ t, bmass t)) := by
  apply tendsto_atTop_ciSup
  · exact fun _ _ h => ENNReal.toReal_mono (measure_ne_top _ _) (busyMono h)
  · refine ⟨1,?_⟩
    rintro _ ⟨t,rfl⟩
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono
      (Set.subset_univ (busy t)) : ρ (busy t) ≤ ρ Set.univ)).trans (by simp)

lemma wlaw (i : Mark) : MeasurePreserving (wof i) M ρ := by
  have hf : MeasurePreserving Prod.fst M claw := ⟨measurable_fst,by
    rw [M,Measure.map_fst_prod,measure_univ,one_smul]⟩
  have he : MeasurePreserving (fun w : Clocks => w i) claw μ := by
    refine ⟨measurable_pi_apply _,?_⟩
    let f : AddHom Clocks S := ⟨fun w => w i, fun _ _ => rfl⟩
    have hm : Measurable f := measurable_pi_apply i
    have hs : Function.Surjective f := fun x => ⟨fun _ => x,rfl⟩
    haveI : (claw.map f).IsAddLeftInvariant := isAddLeftInvariant_map f hm hs
    haveI : IsProbabilityMeasure (claw.map f) := isProbabilityMeasure_map hm.aemeasurable
    exact ((addHaarMeasure_eq_iff (whole S) _).mpr (measure_univ (μ:=claw.map f))).symm
  exact (show MeasurePreserving path μ ρ from ⟨pathMeas,rfl⟩).comp (he.comp hf)

open LearningQueues.JointInput.Revenue Filter
variable {Y : Type} [MeasurableSpace Y]
def holds (x : Process q468_data Y) (i : Mark) (t : ℝ) : Set Y :=
  {w | ∃ n, x.arrival i n w ≤ t ∧ t < x.arrival i n w + x.duration i n w}
lemma holdsMeas (x : Process q468_data Y) (i : Mark) (t : ℝ) :
    MeasurableSet (holds x i t) := by
  simp only [holds,Set.setOf_exists]
  exact MeasurableSet.iUnion fun n => (measurableSet_le (x.arrivalMeas _ _) measurable_const).inter
    (measurableSet_lt measurable_const ((x.arrivalMeas _ _).add (x.durationMeas _ _)))
structure Clock (x : Process q468_data Y) : Prop where
  prior : ∀ᵐ w ∂x.law, ∀ i n, x.arrival i n w + x.duration i n w ≤ x.arrival i (n+1) w
  occ : ∀ i t, (x.law (holds x i t)).toReal = bmass t
lemma law : Clock X := by
  constructor
  · filter_upwards [allgood] with z hz
    intro i n
    change arr (n+1) (wof i z) + wof i z (n+1)/2 ≤ arr (n+1+1) (wof i z)
    rw [arrNext (n+1)]
    linarith [(hz i).1 (n+1)]
  · exact fun i t => congrArg ENNReal.toReal ((wlaw i).measure_preimage (busyMeas t))

theorem q468_physical
    (x : Process q468_data Y) (hc : Clock x) :
    physical x (q468_dispatch x) := by
  filter_upwards [x.paths, hc.prior] with ω hp hn
  intro i n z hz
  have he : (⟨i, n, x.arrival i n ω⟩ : Start q468_network) = z :=
    Option.some.inj hz
  subst z
  refine ⟨le_rfl, ?_, ?_⟩
  · intro i' n' z' hz' hj hk
    have he' : (⟨i', n', x.arrival i' n' ω⟩ : Start q468_network) = z' :=
      Option.some.inj hz'
    subst z'
    exact ⟨hj, hk⟩
  · intro k hk
    change n = k + 1 at hk
    subst n
    refine ⟨i, k, ⟨i, k, x.arrival i k ω⟩, rfl, rfl, rfl, ?_⟩
    exact hn i k

theorem q468_diagonal_count
    (x : Process q468_data Y) (hc : Clock x)
    (i : LearningQueues.I q468_network) (t : ℝ) (ht : 0 ≤ t) :
    (fun ω => (count x (q468_dispatch x) i i t ω : ℝ)) =ᵐ[x.law]
      (fun ω => (x.count i t ω : ℝ) -
        (holds x i t).indicator (fun _ => (1 : ℝ)) ω) := by
  classical
  filter_upwards [x.paths, hc.prior] with ω hp hn
  have hmono : StrictMono (fun k => x.arrival i k ω) :=
    strictMono_nat_of_lt_succ (fun k => ((hp i).2.1 k).2)
  have hmem : ∀ k,
      k ∈ Finset.range (x.count i t ω) ↔ x.arrival i k ω ≤ t := by
    intro k
    rw [Finset.mem_range]
    exact (hp i).2.2.2 t ht k
  have hfinish : ∀ k,
      completed x (q468_dispatch x) i i k t ω ↔
        x.arrival i k ω + x.duration i k ω ≤ t := by
    intro k
    constructor
    · rintro ⟨z, hz, _, _, hle⟩
      have he :
          (⟨i, k, x.arrival i k ω⟩ : Start q468_network) = z :=
        Option.some.inj hz
      subst z
      exact hle
    · intro hle
      refine ⟨⟨i, k, x.arrival i k ω⟩, rfl, rfl, ?_, hle⟩
      exact add_nonneg ((hp i).2.1 k).1.le ((hp i).2.2.1 k).le
  by_cases hlast : ω ∈ holds x i t
  · rw [Set.indicator_of_mem hlast]
    obtain ⟨n, hnt, hlastn⟩ := hlast
    have hnr := (hmem n).mpr hnt
    have hnfinish : ¬ x.arrival i n ω + x.duration i n ω ≤ t := by
      exact not_le.mpr hlastn
    have hfilter :
        (Finset.range (x.count i t ω)).filter
          (fun k => completed x (q468_dispatch x) i i k t ω) =
        (Finset.range (x.count i t ω)).erase n := by
      ext k
      rw [Finset.mem_filter, Finset.mem_erase, hfinish k]
      constructor
      · rintro ⟨hk, hle⟩
        refine ⟨?_, hk⟩
        intro he
        subst k
        exact hnfinish hle
      · rintro ⟨hne, hk⟩
        refine ⟨hk, ?_⟩
        have hkt := (hmem k).mp hk
        have hkn : k < n := by
          by_contra! hge
          have hn' : n+1 ≤ k := by omega
          exact not_lt.mpr (((hn i n).trans (hmono.monotone hn')).trans hkt) hlastn
        exact ((hn i k).trans (hmono.monotone hkn)).trans hnt
    unfold LearningQueues.JointInput.Revenue.count
    rw [hfilter, eq_sub_iff_add_eq]
    have hcard := Finset.card_erase_add_one hnr
    rw [Finset.card_range] at hcard
    exact_mod_cast hcard
  · rw [Set.indicator_of_not_mem hlast, sub_zero]
    have hfilter :
        (Finset.range (x.count i t ω)).filter
          (fun k => completed x (q468_dispatch x) i i k t ω) =
        Finset.range (x.count i t ω) := by
      ext k
      rw [Finset.mem_filter, hfinish k]
      constructor
      · exact fun h => h.1
      · intro hk
        refine ⟨hk, ?_⟩
        by_contra hnot
        have hgt := lt_of_not_ge hnot
        exact hlast ⟨k,(hmem k).mp hk,hgt⟩
    unfold LearningQueues.JointInput.Revenue.count
    rw [hfilter, Finset.card_range]

def q468_run (x : Process q468_data Y) (hc : Clock x) : Run x where
  dispatch := q468_dispatch x
  legal := q468_physical x hc
  integrable := by
    intro i j t ht
    by_cases hij : i = j
    · subst j
      letI : IsProbabilityMeasure x.law := x.probability
      have hi : Integrable
          ((holds x i t).indicator (fun _ => (1 : ℝ))) x.law :=
        (integrable_const (1 : ℝ)).indicator (holdsMeas x i t)
      exact ((Joint468.arrivalMoment x i t ht).1.sub hi).congr
        (q468_diagonal_count x hc i t ht).symm
    · have he :
          (fun ω => (count x (q468_dispatch x) i j t ω : ℝ)) =
            (fun _ : Y => (0 : ℝ)) := by
        funext ω
        rw [q468_off_count x i j hij t ω, Nat.cast_zero]
      rw [he]
      exact integrable_zero _ _ _

theorem q468_expected
    (x : Process q468_data Y) (hc : Clock x)
    (i j : LearningQueues.I q468_network) (t : ℝ) (ht : 0 ≤ t) :
    expected (q468_run x hc) i j t =
      if i = j then t - bmass t else 0 := by
  classical
  change (∫ ω, (count x (q468_dispatch x) i j t ω : ℝ) ∂x.law) = _
  by_cases hij : i = j
  · subst j
    letI : IsProbabilityMeasure x.law := x.probability
    have hi : Integrable
        ((holds x i t).indicator (fun _ => (1 : ℝ))) x.law :=
      (integrable_const (1 : ℝ)).indicator (holdsMeas x i t)
    rw [if_pos rfl, integral_congr_ae (q468_diagonal_count x hc i t ht),
      integral_sub (Joint468.arrivalMoment x i t ht).1 hi,
      (Joint468.arrivalMoment x i t ht).2,
      integral_indicator (holdsMeas x i t), setIntegral_const]
    change t - (x.law (holds x i t)).toReal • (1 : ℝ) =
      t - bmass t
    rw [hc.occ i t, smul_eq_mul, mul_one]
  · simp only [if_neg hij, q468_off_count x i j hij, Nat.cast_zero,
      integral_zero]

theorem q468_stable
    (x : Process q468_data Y) (hc : Clock x) :
    stable (q468_run x hc) := by
  intro i
  refine ⟨⨆ t, bmass t, ?_⟩
  apply bLimit.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hrow :
      (∑ j, expected (q468_run x hc) i j t) =
        t - bmass t := by
    simp [q468_expected x hc i _ t ht]
  rw [hrow]
  change bmass t = 1 * t - (t - bmass t)
  rw [one_mul, sub_sub_cancel]

theorem q468_workload
    (x : Process q468_data Y) (hc : Clock x) :
    workload (q468_run x hc) := by
  intro j t ht
  have hcol :
      (∑ i, expected (q468_run x hc) i j t) =
        t - bmass t := by
    simp [q468_expected x hc _ j t ht]
  rw [hcol]
  change t - bmass t ≤ t * (2 - 1 / 2)
  linarith [show 0 ≤ bmass t from ENNReal.toReal_nonneg]

theorem q468_line_limits
    (x : Process q468_data Y) (hc : Clock x) :
    lineLimits (q468_run x hc) q468_diagonal := by
  intro i j
  by_cases hij : i = j
  · subst j
    have hzero :
        Tendsto (fun t : ℝ => bmass t / t) atTop (𝓝 0) :=
      bLimit.div_atTop tendsto_id
    have hone : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) :=
      tendsto_const_nhds
    have h := hone.sub hzero
    rw [sub_zero] at h
    simp only [q468_diagonal, if_pos rfl]
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    change 1 - bmass t / t =
      expected (q468_run x hc) i i t / t
    rw [q468_expected x hc i i t ht.le, if_pos rfl,
      sub_div, div_self ht.ne']
  · simp only [q468_diagonal, if_neg hij]
    have hz : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds
    apply hz.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [q468_expected x hc i j t ht, if_neg hij, zero_div]

theorem q468_adapted
    (e : WholeReference.Environment (q468_parameter Y) q468_data)
    (hc : Clock e.process) :
    WholeReference.adapted e (q468_run e.process hc)
      (q468_rule (q468_parameter Y)) := by
  constructor
  · intro t _ i n j k
    exact q468_rule_measurable (q468_parameter Y) t i n j k
  · filter_upwards [e.process.paths] with ω hp
    intro t _ i n
    change
      (if 0 ≤ (if e.process.arrival i n ω ≤ t then
          e.process.arrival i n ω else -1) then
        some (⟨i, n, if e.process.arrival i n ω ≤ t then
          e.process.arrival i n ω else -1⟩ : Start q468_network)
       else none) =
      (if e.process.arrival i n ω ≤ t then
        some (⟨i, n, e.process.arrival i n ω⟩ : Start q468_network)
       else none)
    by_cases h : e.process.arrival i n ω ≤ t
    · simp [h, ((hp i).2.1 n).1.le]
    · simp [h]

def q468_joint_run
    (e : WholeReference.Environment (q468_parameter Y) q468_data)
    (hc : Clock e.process) : WholeReference.JointRun e where
  controller := q468_rule (q468_parameter Y)
  trace := q468_run e.process hc
  limits := some q468_diagonal

theorem q468_reachable
    (e : WholeReference.Environment (q468_parameter Y) q468_data)
    (hc : Clock e.process) :
    PlanGraph.Reachable (WholeReference.model (q468_parameter Y))
      (q468_input e) (q468_plan Y) (3 / 8) := by
  let z : WholeReference.Raw (q468_input e) :=
    Sum.inr ⟨e, q468_joint_run e hc⟩
  refine ⟨z, ?_, rfl, ?_⟩
  · change WholeReference.jointOK (q468_input e) e (q468_joint_run e hc)
    refine ⟨rfl, q468_adapted e hc, q468_stable e.process hc,
      q468_workload e.process hc, ?_⟩
    exact ⟨q468_line_limits e.process hc,
      q468_payoff_from_lines (q468_run e.process hc) q468_diagonal
        (q468_line_limits e.process hc)⟩
  · exact q468_diagonal_value


/-- xtheta_def, limit_flows. Whatever the other rows do, a submitted
    infinite-horizon limit has to be an LP maximizer. -/
def sourceLimits (d : WholeReference.Input (q468_parameter Ω))
    (p : WholeReference.Plan (q468_parameter Ω)) (_v : ℝ) : Prop :=
  d.horizon = none → q468_original_fragment d p

theorem accepted : (WholeReference.model (q468_parameter Ω)).accepts (q468_input e) :=
  q468_accepted e valid

theorem referencePair : PlanGraph.Reachable (WholeReference.model (q468_parameter Ω))
    (q468_input e) (q468_plan Ω) (3 / 8) := q468_reachable e law

theorem noLift (m : SubmissionModel Ω) (v : ℝ) :
    ¬ PlanGraph.Reachable (Bound.restrict m sourceLimits) (q468_input e) (q468_plan Ω) v := by
  rintro ⟨z,hz,hp,_⟩
  have hr := hz.2 (show (q468_input e).horizon = none from rfl)
  change m.observe _ z = q468_plan Ω at hp
  rw [hp] at hr
  have heq : q468_diagonal = q468_opposite := Option.some.inj ((fragmentIff e _).mp hr)
  exact (ne_of_lt q468_gap) (congrArg (LearningQueues.rewardRate q468_data) heq)

end Queue468

theorem strictResult : ∀ m : Joint468.SubmissionModel Queue468.Ω,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model (q468_parameter Queue468.Ω))
      (Bound.restrict m Queue468.sourceLimits) := by
  intro m h
  exact Queue468.noLift m _ (((PlanGraph.Strict.allFeasible_iff.mp h).2
    _ Queue468.accepted _ _).mp Queue468.referencePair)

theorem sourceSeparation468 :
    Manuscript.Separated (WholeReference.model (q468_parameter Queue468.Ω)) Queue468.sourceLimits :=
  Manuscript.lift _ _ strictResult

theorem executable468 {X D : Type}
    (k : SourceKernel.Contract (WholeReference.Input (q468_parameter Queue468.Ω)) X
      (WholeReference.Plan (q468_parameter Queue468.Ω)) ℝ D) :
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model (q468_parameter Queue468.Ω))
      (SourceKernel.executable (Manuscript.interpret k Queue468.sourceLimits) indexedSheet) :=
  sourceSeparation468 k

end
#print axioms Queue468.accepted
#print axioms Queue468.referencePair
#print axioms strictResult
#print axioms executable468
