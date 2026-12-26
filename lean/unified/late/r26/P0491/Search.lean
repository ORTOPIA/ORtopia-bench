import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Algebra.BigOperators.Fin
import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open Classical
open scoped BigOperators
namespace PosteriorTrap
open ArrivalLearning MeasureTheory Set
open scoped Interval
-- Nonexistence lemma ported from r17/review-kit/P0491/Upgrade.lean.
def quote (x : ℝ) := -Real.log x
def rate (x : ℝ) := Real.exp (- (max (quote x) 0))
theorem measurableQuote : Measurable quote := Real.measurable_log.neg
theorem positive (x : ℝ) : 0 < rate x := Real.exp_pos _
theorem upper {x : ℝ} (hx : 0 < x) : rate x ≤ x := by
  calc
    _ ≤ Real.exp (Real.log x) := by
      apply Real.exp_le_exp.mpr
      simpa [quote] using neg_le_neg (le_max_left (quote x) 0)
    _ = x := Real.exp_log hx
theorem impossible (f : ℝ → ℝ)
    (h : ∀ t : ℝ, 0 ≤ t → f t = ∫ u in (0:ℝ)..t, rate (f u)) : False := by
  obtain ⟨t,ht,hb,hne⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1/2 ∧ f t ≠ 0 := by
    by_contra! z
    have eq : (∫ u in (0:ℝ)..(1/2:ℝ), rate (f u)) = ∫ _ in (0:ℝ)..(1/2:ℝ), (1:ℝ) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at hu
      simp [z u hu.1 hu.2, rate,quote]
    have q := h (1/2) (by norm_num)
    rw [eq,z _ (by norm_num) (by norm_num)] at q
    norm_num at q
  let g := fun u => rate (f u)
  have hI : IntervalIntegrable g volume 0 t := by
    by_contra bad
    exact hne ((h t ht).trans (intervalIntegral.integral_undef bad))
  have hm : ∀ u ∈ Icc (0:ℝ) t, f u ≤ f t := by
    intro u hu
    rw [h u hu.1,h t ht]
    exact intervalIntegral.integral_mono_interval le_rfl hu.1 hu.2
      (Filter.eventually_of_forall fun v => (positive (f v)).le) hI
  have hp : ∀ u ∈ Ioc (0:ℝ) t, 0 < f u := by
    intro u hu
    have hIu : IntegrableOn g (Ioc (0:ℝ) u) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := volume) (f:=g) ht).mp hI).mono_set
        (Ioc_subset_Ioc_right hu.2)
    rw [h u hu.1.le,intervalIntegral.integral_of_le hu.1.le]
    apply (integral_pos_iff_support_of_nonneg (fun v => (positive (f v)).le) hIu).mpr
    have hs : Function.support g = Set.univ := Set.eq_univ_of_forall fun v => (positive (f v)).ne'
    rw [hs,Measure.restrict_apply_univ,Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hu.1)
  have hcomp : (∫ u in (0:ℝ)..t, g u) ≤ ∫ _ in (0:ℝ)..t, f t := by
    rw [intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le ht]
    apply integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := volume) (f:=g) ht).mp hI)
      (integrableOn_const.mpr (.inr measure_Ioc_lt_top))
    exact (ae_restrict_mem measurableSet_Ioc).mono fun u hu =>
      (upper (hp u hu)).trans (hm u ⟨hu.1.le,hu.2⟩)
  have ht' : 0 < t := lt_of_le_of_ne ht (by
    rintro rfl
    apply hne
    simpa using h 0 le_rfl)
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at hcomp
  have htq : f t = ∫ u in (0:ℝ)..t, g u := h t ht
  rw [← htq] at hcomp
  exact (not_lt.mpr hcomp) (mul_lt_of_lt_one_left (hp t ⟨ht',le_rfl⟩) (by linarith))
abbrev p : Parameter := ⟨1,1⟩
def expLaw : Input p where
  discount := 1
  shape := fun _ => 1
  rate := fun _ => 1
  weight := fun _ => 1
  cdf := fun x => 1 - Real.exp (-(max x 0))
  density := fun x => Real.exp (-x)
  quantile := fun u => - Real.log u
  valid := by norm_num
  sumWeight := by simp [p,Fin.sum_univ_one]

theorem legal : valuationLaw expLaw := by
  refine ⟨by decide, Real.measurable_log.neg, ?_, ?_, ?_, ?_⟩
  · intro u hu
    exact neg_nonneg.mpr (Real.log_nonpos hu.1.le hu.2.le)
  · intro y
    change 0 ≤ 1 - Real.exp (-(max y 0)) ∧ 1 - Real.exp (-(max y 0)) ≤ 1 ∧
      (y ≤ 0 → 1 - Real.exp (-(max y 0)) = 0) ∧
      volume {u : ℝ | u ∈ Ioo (0:ℝ) 1 ∧ -Real.log u < y} = ENNReal.ofReal (1 - Real.exp (-(max y 0)))
    refine ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))),
      sub_le_self _ (Real.exp_pos _).le,fun h => by simp [max_eq_right h],?_⟩
    have eq : {u : ℝ | u ∈ Ioo (0:ℝ) 1 ∧ -Real.log u < y} = Ioo (Real.exp (-y)) 1 := by
      ext u
      constructor
      · rintro ⟨hu,h⟩
        exact ⟨(Real.lt_log_iff_exp_lt hu.1).mp (by linarith),hu.2⟩
      · intro hu
        have up : 0 < u := (Real.exp_pos _).trans hu.1
        exact ⟨⟨up,hu.2⟩,by linarith [(Real.lt_log_iff_exp_lt up).mpr hu.1]⟩
    rw [eq,Real.volume_Ioo]
    rcases le_total 0 y with h|h
    · rw [max_eq_left h]
    · rw [max_eq_right h]
      have he : 1 ≤ Real.exp (-y) := Real.one_le_exp_iff.mpr (neg_nonneg.mpr h)
      simp [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr he)]
  · intro x hx
    refine ⟨(Real.exp_pos _).le,?_,((differentiableAt_id.neg).exp)⟩
    have h : HasDerivAt (fun u : ℝ => 1 - Real.exp (-u)) (Real.exp (-x)) x := by
      simpa using (((hasDerivAt_id' x).neg.exp).const_sub (1:ℝ))
    apply h.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with z hz
    simp [expLaw,max_eq_left hz.le]
  · intro x y hx xy _ _
    have hy := hx.trans_le xy
    simp [expLaw,demand,max_eq_left hx.le,max_eq_left hy.le,(Real.exp_pos _).ne']

def rule : Candidate.PosteriorRule p := fun _ z => quote ((z 0).2.1 - 1)
theorem ruleMeasurable :
    Measurable (fun z : Nat × (Fin p.components → ℝ × ℝ × ℝ) => rule z.1 z.2) := by
  apply measurableQuote.comp
  exact ((((measurable_pi_apply _).comp measurable_snd).snd).fst).sub measurable_const
theorem ruleQuote (b : ℝ) :
    Candidate.quote expLaw rule 0 b = (quote b : EReal) := by
  simp [Candidate.quote,rule,posterior,expLaw,p]
theorem sharedTrap :
    (model p).accepts expLaw ∧
    Measurable (fun z : Nat × (Fin p.components → ℝ × ℝ × ℝ) => rule z.1 z.2) ∧
    (¬ ∃ x, (model p).feasible expLaw x ∧ ∀ b : Set.Ici (0:ℝ),
      (model p).observe expLaw x 0 b = quote b.val) ∧
    (¬ ∃ x, (submitted p).feasible expLaw x ∧ x.1 = rule) := by
  have excl : ¬ ∃ x, (model p).feasible expLaw x ∧ ∀ b : Set.Ici (0:ℝ),
      (model p).observe expLaw x 0 b = quote b.val := by
    rintro ⟨x,hx,hq⟩
    have formula (t : ℝ) (ht : 0 ≤ t) : x.exposure 0 0 t = ∫ u in (0:ℝ)..t,
        demand expLaw (x.price 0 (x.exposure 0 0 u)) := by
      simpa using (hx 0).2.2.1 0 t le_rfl ht
    have pos (t : ℝ) (ht : 0 ≤ t) : 0 ≤ x.exposure 0 0 t := by
      rw [formula t ht]
      apply intervalIntegral.integral_nonneg ht
      intro u _
      simp [demand,expLaw,(Real.exp_pos _).le]
    apply impossible (x.exposure 0 0)
    intro t ht
    rw [formula t ht]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le ht] at hu
    have q : x.price 0 (x.exposure 0 0 u) = quote (x.exposure 0 0 u) := hq ⟨_,pos u hu.1⟩
    simp [q,demand,expLaw,rate]
  refine ⟨legal,ruleMeasurable,excl,?_⟩
  rintro ⟨x,hx,hg⟩
  apply excl
  refine ⟨x.2,hx.1,?_⟩
  intro b
  have q := hx.2.2 0 b.val b.property
  rw [hg] at q
  exact EReal.coe_eq_coe_iff.mp (q.trans (ruleQuote _))
#print axioms sharedTrap
end PosteriorTrap
end
noncomputable section
namespace Invert491
open ArrivalLearning MeasureTheory Set
open scoped BigOperators
variable {p : Parameter}
def code (d : Input p) (j : Fin p.components) (r : Realization p) : Candidate.PosteriorRule p :=
  fun left post => ∑ i : Fin p.units, if left = p.units - i.val then
    r.price i ((post j).2.1 - d.rate j) else 0
theorem reads (d : Input p) (j : Fin p.components) (r : Realization p)
    (i : Fin p.units) (b : ℝ) :
    code d j r (p.units - i.val) (posterior d i.val b) = r.price i b := by
  unfold code
  rw [Finset.sum_eq_single i]
  · simp [posterior]
  · intro u _ h
    have ne : p.units - i.val ≠ p.units - u.val := by omega
    rw [if_neg ne]
  · simp
theorem restored (d : Input p) (hd : valuationLaw d) (r : Realization p) (hr : admissible d r) :
    ∃ y, (submitted p).feasible d y ∧
       (submitted p).observe d y = (model p).observe d r ∧
       (submitted p).value d y = (model p).value d r := by
  let j : Fin p.components := ⟨0,hd.1⟩
  refine ⟨(code d j r,r),⟨hr,?_,?_⟩,rfl,rfl⟩
  · change Measurable (fun z : ℕ × (Fin p.components → ℝ × ℝ × ℝ) =>
      ∑ i : Fin p.units, if z.1 = p.units - i.val then r.price i ((z.2 j).2.1 - d.rate j) else 0)
    apply Finset.measurable_sum
    intro i _
    have ev : Measurable (fun z : ℕ × (Fin p.components → ℝ × ℝ × ℝ) => z.2 j) :=
      (measurable_pi_apply j).comp measurable_snd
    exact Measurable.ite (measurable_fst (measurableSet_singleton (p.units - i.val)))
      ((hr i).1.comp (ev.snd.fst.sub measurable_const)) measurable_const
  · intro i b _
    simp only [Candidate.quote, if_neg (not_le.mpr i.isLt), reads]
#print axioms reads
#print axioms restored
end Invert491
end

-- Start of r23 mathematical audit
namespace R23Posterior
open ArrivalLearning MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {p : Parameter}
theorem normalized (d : Input p) (n : ℕ) (b : ℝ)
    (h : 0 < ∑ i, likelihood d n b i) :
    (∑ i, (posterior d n b i).2.2) = 1 := by
  simp only [posterior,← Finset.sum_div]
  exact div_self h.ne'
theorem inventory (d : Input p) (r : Realization p) (hidden : ℝ) (s : State)
    (m : List (ℝ × ℝ)) (h : s.sold ≤ p.units) :
    s.sold ≤ (m.foldl (afterArrival d r hidden) s).sold ∧
    (m.foldl (afterArrival d r hidden) s).sold ≤ p.units := by
  induction m generalizing s with
  | nil => exact ⟨le_rfl,h⟩
  | cons a m ih =>
    let s' := afterArrival d r hidden s a
    have step : s.sold ≤ s'.sold ∧ s'.sold ≤ p.units := by
      dsimp only [s',afterArrival]
      split
      · split <;> simp only <;> omega
      · exact ⟨le_rfl,h⟩
    exact ⟨step.1.trans (ih s' step.2).1,(ih s' step.2).2⟩
theorem empty (d : Input p) (r : Realization p) (hidden : ℝ) (s : State)
    (m : List (ℝ × ℝ)) (h : p.units ≤ s.sold) (hz : s.lastReceipt = 0) :
    (m.foldl (afterArrival d r hidden) s).lastReceipt = 0 ∧
    (m.foldl (afterArrival d r hidden) s).exposure = s.exposure := by
  induction m generalizing s with
  | nil => exact ⟨hz,rfl⟩
  | cons a m ih =>
    simp only [List.foldl_cons,afterArrival,dif_neg (not_lt.mpr h)]
    exact ih _ h rfl

theorem soldOut (d : Input p) (h : p.units = 0) (r : Realization p) :
    (model p).value d r = 0 := by
  have hz (sign : ℝ) : expectedPart d r sign = 0 := by
    have e (hidden : ℝ) (n : ℕ) (m : Fin (n+1) → ℝ × ℝ) :
        ((List.ofFn m).foldl (afterArrival d r hidden) ⟨0,0,0,0⟩).lastReceipt = 0 :=
      (empty d r hidden ⟨0,0,0,0⟩ _ h.le rfl).1
    simp only [expectedPart,e]
    simp
  simp [model,hz]

-- Observations after an arbitrary rejected arrival cannot be used as a signal:
-- waiting t, then u, carries the same exposure as simply waiting t+u.
theorem invisible (d : Input p) (r : Realization p) (hr : admissible d r)
    (i : Fin p.units) (b t u : ℝ) (hb : 0 ≤ b) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (j : Fin p.components) :
    Invert491.code d j r (p.units-i.val) (posterior d i.val
      (r.exposure i (r.exposure i b t) u)) = r.price i (r.exposure i b (t+u)) := by
  rw [Invert491.reads,← (hr i).2.2.2 b t u hb ht hu]

theorem sameSalesRules (d : Input p) (hd : valuationLaw d) (q : PublishedPolicy p) (v : EReal) :
    (∃ r, (model p).feasible d r ∧ (model p).observe d r = q ∧ (model p).value d r = v) ↔
    (∃ x, (submitted p).feasible d x ∧ (submitted p).observe d x = q ∧ (submitted p).value d x = v) := by
  constructor
  · rintro ⟨r,hr,hp,hv⟩
    obtain ⟨x,hx,ho,he⟩ := Invert491.restored d hd r hr
    exact ⟨x,hx,ho.trans hp,he.trans hv⟩
  · rintro ⟨x,hx,hp,hv⟩
    exact ⟨x.2,hx.1,hp,hv⟩
#print axioms normalized
#print axioms inventory
#print axioms empty
#print axioms soldOut
#print axioms invisible
#print axioms sameSalesRules
end
end R23Posterior

namespace Prior26
noncomputable section
open ArrivalLearning MeasureTheory
open scoped BigOperators
abbrev p : Parameter := ⟨1,2⟩
def mixture : Input p where
  discount := 1
  shape _ := 1
  rate i := if i.val=0 then 1 else 1/2
  weight _ := 1/2
  cdf := PosteriorTrap.expLaw.cdf
  density := PosteriorTrap.expLaw.density
  quantile := PosteriorTrap.expLaw.quantile
  valid := by
    refine ⟨one_pos, fun i => ⟨one_pos,?_,by norm_num⟩⟩
    dsimp only
    split <;> norm_num
  sumWeight := by norm_num [p,Fin.sum_univ_two]

theorem validLaw : valuationLaw mixture := ⟨by decide,PosteriorTrap.legal.2⟩
def policy : Realization p where
  price _ _ := 0
  exposure _ b t := b+t
theorem unitAcceptance : demand mixture 0 = 1 := by
  simp [demand,mixture,PosteriorTrap.expLaw]
theorem admissiblePrice : admissible mixture policy := by
  intro i
  refine ⟨measurable_const,measurable_fst.add measurable_snd,?_,?_⟩
  · intro b t _ _
    simp [policy,unitAcceptance]
  · intro b t u _ _ _
    simp [policy,add_assoc]

-- Prior shape one in each component. In the absence of sales at price zero,
-- the Gamma ratio in original.likelihood cancels, leaving b/(b+t).
def mass (t : ℝ) (j : Fin p.components) :=
  mixture.weight j * mixture.rate j / (mixture.rate j+t)
def post (t : ℝ) (j : Fin p.components) := mass t j / ∑ i, mass t i
def intensity (t : ℝ) := ∑ j, post t j * (mixture.shape j/(mixture.rate j+t))
def paperDrift (t : ℝ) (j : Fin p.components) :=
  post t j * (mixture.shape j/(mixture.rate j+t)-intensity t)
def draftDrift (t : ℝ) (j : Fin p.components) :=
  demand mixture (policy.price 0 t) * post t j *
     (intensity t-mixture.shape j/(mixture.rate j+t))

theorem sumTwo (f : Fin p.components → ℝ) :
    ∑ i, f i = f 0 + f 1 := Fin.sum_univ_two f
theorem rowConflict :
    post 0 0 = 1/2 ∧ post 0 1 = 1/2 ∧ intensity 0 = 3/2 ∧
    paperDrift 0 0 = -(1/4) ∧ draftDrift 0 0 = 1/4 ∧
    ¬ ∃ v, v = paperDrift 0 0 ∧ v = draftDrift 0 0 := by
  simp only [paperDrift,draftDrift,intensity,post,sumTwo]
  norm_num [mass,policy,unitAcceptance,
    demand,mixture,PosteriorTrap.expLaw,p,Fin.sum_univ_two]

def bayes (t : ℝ) := (1+2*t)/(2+3*t)
theorem noSale (t : ℝ) (ht : 0 ≤ t) : post t 0 = bayes t := by
  norm_num [post,mass,mixture,p,Fin.sum_univ_two,bayes]
  have h1 : 0 < 1+t := by linarith
  have h2 : 0 < 1/2+t := by linarith
  have h3 : 0 < 2+3*t := by linarith
  field_simp <;> ring

theorem actualDrift :
    HasDerivAt bayes (draftDrift 0 0) 0 ∧ ¬HasDerivAt bayes (paperDrift 0 0) 0 := by
  have h : HasDerivAt bayes (1/4) 0 := by
    have hi := hasDerivAt_id' (0:ℝ)
    have a := (hi.const_mul (2:ℝ)).const_add 1
    have b := (hi.const_mul (3:ℝ)).const_add 2
    have e := a.div b (by norm_num)
    norm_num at e
    exact e
  rw [rowConflict.2.2.2.1,rowConflict.2.2.2.2.1]
  exact ⟨h,fun h' => (by norm_num : (1:ℝ)/4 ≠ -(1/4)) (h.unique h')⟩

theorem separation : valuationLaw mixture ∧ admissible mixture policy ∧
    (∀ t, 0 ≤ t → post t 0 = bayes t) ∧
    HasDerivAt bayes (draftDrift 0 0) 0 ∧ ¬HasDerivAt bayes (paperDrift 0 0) 0 :=
  ⟨validLaw,admissiblePrice,noSale,actualDrift⟩

#print axioms validLaw
#print axioms admissiblePrice
#print axioms rowConflict
#print axioms noSale
#print axioms actualDrift
#print axioms separation
end
end Prior26

namespace Prior26
noncomputable section
set_option maxHeartbeats 3000000

theorem entireInterval (t : ℝ) (ht : 0 ≤ t) :
    paperDrift t 0 < 0 ∧ 0 < draftDrift t 0 ∧
    HasDerivAt bayes (draftDrift t 0) t ∧ ¬ HasDerivAt bayes (paperDrift t 0) t := by
  have m0 : 0 < mass t 0 := by norm_num [mass,mixture]; positivity
  have m1 : 0 < mass t 1 := by norm_num [mass,mixture]; positivity
  have one : post t 0 + post t 1 = 1 := by
    unfold post
    rw [sumTwo,← add_div,div_self (add_pos m0 m1).ne']
  have wt : post t 1 = (1+t)/(2+3*t) := by
    rw [noSale t ht] at one
    rw [show post t 1 = 1-bayes t by linarith]
    unfold bayes
    field_simp <;> ring
  have diff : draftDrift t 0 = 1/(2+3*t)^2 := by
    unfold draftDrift intensity
    rw [sumTwo]
    change ArrivalLearning.demand mixture 0 * post t 0 *
      (post t 0 * (1/(1+t)) + post t 1 * (1/((1:ℝ)/2+t)) - 1/(1+t)) = _
    rw [unitAcceptance,noSale t ht,wt]
    unfold bayes
    have h1 : 0 < 1+t := by linarith
    have h2 : 0 < 1/2+t := by linarith
    have h3 : 0 < 2+3*t := by linarith
    field_simp <;> ring
  have opposite : paperDrift t 0 = -draftDrift t 0 := by
    simp only [paperDrift,draftDrift,policy,unitAcceptance]
    ring
  have dp : 0 < draftDrift t 0 := by rw [diff]; positivity
  have dn : paperDrift t 0 < 0 := by rw [opposite]; exact neg_neg_of_pos dp
  have h : HasDerivAt bayes (draftDrift t 0) t := by
    have hi := hasDerivAt_id' t
    have a := (hi.const_mul (2:ℝ)).const_add 1
    have b := (hi.const_mul (3:ℝ)).const_add 2
    have e := a.div b (by change (2:ℝ)+3*t ≠ 0; positivity)
    rw [diff,show (1:ℝ) = (2*1)*(2+3*t)-(1+2*t)*(3*1) by ring]
    exact e
  exact ⟨dn,dp,h,fun hh => (dn.trans dp).ne (hh.unique h)⟩
#print axioms entireInterval
end
end Prior26
