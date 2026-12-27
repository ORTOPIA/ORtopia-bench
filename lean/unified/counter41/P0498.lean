import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Submission
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 6400
namespace Offer
open PrivateScalarPricing MeasureTheory
open scoped BigOperators
variable {p : GParam}
abbrev Tape (p : GParam) := (T p → ℝ) × (T p → ℝ)
abbrev Record (p : GParam) := (T p → Fin 9) × (T p → Bool) × Tape p
theorem privateInequality (d : GInput p) (f : Tape p → ℝ) (hf : ∀ u, 0 ≤ f u) :
    (∫ u, f u) ≤ Real.exp (d.eps1+d.eps2)*(∫ u, f u)+d.delta1+d.delta2 := by
  have e := d.valid.2.2.2.2
  have bound := Real.one_le_exp_iff.mpr (add_pos e.1 e.2.1).le
  have v : 0 ≤ ∫ u, f u := integral_nonneg hf
  exact (le_add_of_le_of_nonneg
    (le_add_of_le_of_nonneg (le_mul_of_one_le_left v bound) e.2.2.1.le) e.2.2.2.2.1.le)
abbrev par : GParam := ⟨3,2,1,by decide⟩
def exampleInput : GInput par where
  context := fun t => if t.val=0 then 0 else 8
  endpoints := ⟨⟨0,rfl⟩,⟨1,rfl⟩⟩
  theta := 1
  rho := 1
  gamma := 1
  eps1 := 1
  eps2 := 1
  delta1 := 1/4
  delta2 := 1/4
  valid := by norm_num
  marks := fun _ => ⟨fun _ => 1/2,fun _ => 1/2,fun _ => 0,fun _ => 0,fun _ => by norm_num⟩
end Offer
end


/- The scalar pricing interface fixes the feature independently of the offer.
   Extend it to the submitted joint law on a single price-dependent feature.
   During exploration and on every candidate execution the old specialization
   is exact. In the reference maximization the feature uses the POSTED price,
   held fixed while the trial price varies, as printed in line 10. -/
namespace Pricing41
noncomputable section
open Offer PrivateScalarPricing MeasureTheory
open scoped BigOperators
set_option autoImplicit false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1200000

def data : GInput par := { exampleInput with
  context := fun t => if t.val < 2 then 0 else 8
  endpoints := ⟨⟨0,rfl⟩,⟨2,rfl⟩⟩
  gamma := 1/8
  valid := by norm_num [exampleInput] }

def phi (a : Fin 9) (b : ℝ) : ℝ :=
  if a.val = 8 ∧ 3/4 < b then 0 else (1+(a.val:ℝ)/8)/2
theorem featureBound (a : Fin 9) (b : ℝ) : |phi a b| ≤ 1 := by
  have aux : (a.val:ℝ) ≤ 8 := by exact_mod_cast Nat.le_of_lt_succ a.isLt
  unfold phi
  split
  · norm_num
  · rw [abs_of_nonneg (by positivity)]
    linarith

theorem link (z : ℝ) : 0 < logistic z ∧ logistic z < 1 := by
  unfold logistic
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith [Real.exp_pos (-z)])⟩

def m (z : ℝ) := Real.log (1+Real.exp z)
def K := 2 + 2*Real.exp 2
theorem family (z : ℝ) :
    Real.exp (0*z - m z) = 1-logistic z ∧
    Real.exp (1*z - m z) = logistic z ∧
    HasDerivAt m (logistic z) z := by
  have h := Real.exp_log (show 0 < 1+Real.exp z by positivity)
  unfold m logistic
  rw [Real.exp_sub, Real.exp_sub, h, Real.exp_neg]
  refine ⟨?_,?_,?_⟩
  · rw [zero_mul,Real.exp_zero]
    field_simp
    <;> ring_nf <;> simp
  · rw [one_mul]
    field_simp
    <;> ring_nf <;> simp
  · convert ((Real.hasDerivAt_exp z).const_add (1:ℝ)).log (by positivity) using 1
    field_simp
    <;> ring_nf <;> simp

theorem linkRegular : StrictMono logistic ∧ ContDiff ℝ 1 logistic ∧ 1 ≤ K ∧
    ∀ z, |z| ≤ 2 → K⁻¹ ≤ deriv logistic z ∧ deriv logistic z ≤ K := by
  have hK : 1 ≤ K := by unfold K; linarith [Real.exp_pos 2]
  refine ⟨?_,?_,hK,?_⟩
  · intro x y h
    exact one_div_lt_one_div_of_lt (by positivity)
      (add_lt_add_left (Real.exp_lt_exp.mpr (neg_lt_neg h)) 1)
  · exact contDiff_const.div (contDiff_const.add contDiff_id.neg.exp) (fun z => by
      change 1+Real.exp (-z) ≠ 0
      positivity)
  · intro z hz
    have h := ((hasDerivAt_id' z).neg.exp.const_add (1:ℝ)).inv (by positivity)
    have eq : deriv logistic z = (2+Real.exp z+Real.exp (-z))⁻¹ := by
      unfold logistic
      simp only [one_div]
      rw [h.deriv, Real.exp_neg]
      field_simp
      <;> ring_nf <;> simp
    rw [eq]
    constructor
    · rw [← one_div, ← one_div]
      apply one_div_le_one_div_of_le (by positivity) (show 2+Real.exp z+Real.exp (-z) ≤ K by
        unfold K
        linarith [Real.exp_le_exp.mpr (abs_le.mp hz).2, Real.exp_le_exp.mpr
          (show -z ≤ 2 by linarith [(abs_le.mp hz).1])])
    · apply le_trans _ hK
      rw [← one_div, div_le_one (by positivity)]
      linarith [Real.exp_pos z,Real.exp_pos (-z)]

theorem noise (p l : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (1-p)*(-p)+p*(1-p) = 0 ∧
    (1-p)*Real.exp (l*(-p))+p*Real.exp (l*(1-p)) ≤ Real.exp (l^2*2^2/2) := by
  refine ⟨by ring, ?_⟩
  have hn : 0 ≤ 1-p := by linarith
  have a : |-p| ≤ 1 := by rwa [abs_neg, abs_of_nonneg hp]
  have b : |1-p| ≤ 1 := by rw [abs_of_nonneg hn]; linarith
  have mul : ∀ z : ℝ, |z| ≤ 1 → |l*z| ≤ |l| := by
    intro z hz
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg l) hz
  by_cases h : |l| ≤ 1
  · have small : ∀ z : ℝ, |z| ≤ 1 → Real.exp (l*z) ≤ 1+l*z+l^2 := by
      intro z hz
      have e := Real.abs_exp_sub_one_sub_id_le ((mul z hz).trans h)
      linarith [le_trans (le_abs_self _) e, sq_le_sq.mpr (mul z hz)]
    linarith [mul_le_mul_of_nonneg_left (small _ a) hn, mul_le_mul_of_nonneg_left (small _ b) hp,
      Real.add_one_le_exp (l^2*2^2/2), sq_nonneg l]
  · have big : ∀ z : ℝ, |z| ≤ 1 → Real.exp (l*z) ≤ Real.exp (l^2*2^2/2) := by
      intro z hz
      apply Real.exp_le_exp.mpr
      have e := mul_le_mul_of_nonneg_left (le_of_not_ge h) (abs_nonneg l)
      rw [← sq, sq_abs] at e
      linarith [(le_abs_self _).trans (mul z hz),sq_nonneg l]
    linarith [mul_le_mul_of_nonneg_left (big _ a) hn, mul_le_mul_of_nonneg_left (big _ b) hp]

variable {p : GParam}
def published (u : Record p) (t : T p) := if t.val < p.explore then u.2.2.1 t else 3/4
def output (d : GInput p) (k : Fin 128) : Trace p where
  price := fun t => if t.val < p.explore then (d.marks k).explore t else 3/4
  sale := fun t => decide ((d.marks k).buy t < logistic (feature d t*d.theta))
  cache := fun _ => d.rho
  calls := fun _ => 0
  estimate := fun _ => 0
def witness (d : GInput p) : (submitted p).Raw d := (output d,published,fun _ _ => 0)
set_option maxHeartbeats 1000000 in
theorem allowed (d : GInput p) : (submitted p).feasible d (witness d) := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · apply measurable_pi_lambda
    intro t
    by_cases h : t.val < p.explore
    · simp only [witness,published,if_pos h]
      exact (measurable_pi_apply t).comp measurable_snd.snd.fst
    · simp only [witness,published,if_neg h]
      exact measurable_const
  · intro t a y u hu
    constructor
    · by_cases h : t.val < p.explore
      · simpa only [witness,published,if_pos h] using (hu t).1
      · norm_num [witness,published,h]
    · intro b z v hv
      simp only [witness,published,(hv.2.1 t).2 le_rfl]
  · intro t a y u h
    exact if_pos h.2
  · intro t a b y z g _
    apply privateInequality d
    intro u
    split
    · split <;> norm_num
    · exact le_rfl
  · intro k
    refine ⟨?_,rfl,?_⟩
    · exact fun t => ⟨⟨((d.marks k).uniforms t).1,((d.marks k).uniforms t).2.1⟩,le_rfl,zero_le_one⟩
    · intro t
      simp only [witness,output,logistic,feature,decide_eq_true_eq,neg_mul]

def cache (released : ℝ) := if 2 < 1+released then 1+released else 1
def scoreAt (a : Fin 9) (c e posted trial : ℝ) :=
  let v := phi a posted
  min 1 (trial*logistic (v*e) + (1/8)*Real.sqrt (v^2/c))
def line10 (r e b : ℝ) :=
  0 ≤ b ∧ b ≤ 1 ∧ ∀ q : ℝ, 0 ≤ q → q ≤ 1 →
    scoreAt 8 (cache r) e b q ≤ scoreAt 8 (cache r) e b b

theorem onlyOne (r e b : ℝ) : line10 r e b ↔ b = 1 := by
  have hc : 1 ≤ cache r := by unfold cache; split <;> linarith
  have cp : 0 < cache r := by linarith
  constructor
  · rintro ⟨hb,ht,h⟩
    have h1 := h 1 zero_le_one le_rfl
    by_contra ne
    have b1 := lt_of_le_of_ne ht ne
    let v := phi 8 b
    let u := logistic (v*e)
    let w := (1/8)*Real.sqrt (v^2 / cache r)
    have hu : 0 < u := (link _).1
    have hu' : u ≤ 1 := (link _).2.le
    have hw : b*u+w < 1 := by
      by_cases low : b ≤ 3/4
      · have a : v^2/cache r ≤ 1 := by
          rw [div_le_one cp]
          exact le_trans (by simpa only [one_pow] using sq_le_sq.mpr (show |v| ≤ |(1:ℝ)| by rw [abs_one]; exact featureBound 8 b)) hc
        have j := Real.sqrt_le_sqrt a
        rw [Real.sqrt_one] at j
        dsimp only [w]
        linarith [mul_le_of_le_one_right hb hu']
      · have hz : v = 0 := by exact if_pos ⟨rfl,lt_of_not_ge low⟩
        have he : w = 0 := by simp [w,hz]
        linarith [mul_le_of_le_one_right hb hu']
    have gt : min 1 (b*u+w) < min 1 (1*u+w) := by
      rw [min_eq_right hw.le]
      exact lt_min hw (add_lt_add_right (mul_lt_mul_of_pos_right b1 hu) w)
    exact (not_lt_of_ge h1) gt
  · rintro rfl
    refine ⟨zero_le_one,le_rfl,?_⟩
    intro q _ hq
    exact min_le_min_left _ (add_le_add_right (mul_le_mul_of_nonneg_right hq (link _).1.le) _)

def paid (b : ℝ) := b*logistic (phi 8 b*1)
theorem gap (r e b prior : ℝ) (h : line10 r e b) :
    prior + paid b < prior + paid (3/4) := by
  rw [(onlyOne _ _ _).mp h]
  have ex : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1:ℝ) ≠ 0)]
  have he : Real.exp (-1) < 1/2 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) ex
  have hl : 2/3 < logistic 1 := by
    unfold logistic
    rw [lt_div_iff (by positivity)]
    linarith
  have a : phi 8 1 = 0 := if_pos ⟨rfl, by norm_num⟩
  have c : phi 8 (3/4) = 1 := by
    unfold phi
    rw [if_neg (by simp)]
    change (1 + ((8:ℕ):ℝ)/8)/2 = 1
    norm_num
  have h0 : logistic 0 = 1/2 := by norm_num [logistic]
  unfold paid
  rw [a,c,zero_mul,one_mul,one_mul,h0]
  linarith

theorem candidateFeature (y : T par → Bool) (u : Tape par) (t : T par) :
    submittedFeature phi (data.context t) (published (data.context,y,u) t) = feature data t := by
  unfold submittedFeature
  by_cases h : t.val < 2
  · unfold phi
    rw [if_neg (by simp [data,h])]
    rfl
  · unfold phi
    rw [if_neg (by simp [published,par,h])]
    rfl

def mass (z : ℝ) (b : Bool) := if b then logistic z else 1-logistic z
def joint (price : Record par → T par → ℝ) :=
  ∑ y : T par → Bool, (∏ t : T par, mass (feature data t * data.theta) (y t)) *
    ∫ u : Tape par, if ∀ t, (0 ≤ u.1 t ∧ u.1 t ≤ 1) ∧ (0 ≤ u.2 t ∧ u.2 t ≤ 1) then
      ∑ t : T par, price (data.context,y,u) t * (if y t then 1 else 0) else (0:ℝ)

theorem liveValue :
    (submitted par).sense = ModelJudge.Sense.max ∧
    (submitted par).value data (witness data) = joint published := by
  constructor
  · rfl
  · simp only [submitted,witness,joint,mass,feature,logistic,neg_mul]

def payoff (prev b : ℝ) :=
  ∑ y : Bool, mass (phi 8 b*1) y * (prev + b * (if y then 1 else 0))
theorem conditional (prev b : ℝ) : payoff prev b = prev + paid b := by
  simp [payoff,Fintype.sum_bool,mass,paid]
  <;> ring

def privatePayoff (prev b : ℝ) :=
  ∑ y : Bool, mass (submittedFeature phi 8 b*1) y * (prev + b * (if y then 1 else 0))

theorem refutation :
    (submitted par).feasible data (witness data) ∧
    (submitted par).sense = ModelJudge.Sense.max ∧
    (submitted par).value data (witness data) = joint published ∧
    (∀ y u t, submittedFeature phi (data.context t) (published (data.context,y,u) t) = feature data t) ∧
    ∀ (y : T par → Bool) (u : Tape par) (r e b prev : ℝ),
      line10 r e b → payoff prev b < privatePayoff prev (published (data.context,y,u) 2) := by
  refine ⟨allowed _,liveValue.1,liveValue.2,candidateFeature,?_⟩
  intro y u r e b prev h
  change payoff prev b < payoff prev (3/4)
  rw [conditional,conditional]
  exact gap r e b prev h

/-- The same law of the two exploration periods is used on each side.
    Integrate over any such law, including the random releases and estimates.
    The last purchase has already been integrated out in 'conditional'. -/
theorem expectedGap {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (r e b prev : Ω → ℝ) (hint : Integrable prev μ)
    (h : ∀ ω, line10 (r ω) (e ω) (b ω)) :
    (∫ ω, payoff (prev ω) (b ω) ∂μ) < ∫ ω, privatePayoff (prev ω) (3/4) ∂μ := by
  change _ < ∫ ω, payoff (prev ω) (3/4) ∂μ
  have eq : b = fun _ => 1 := funext fun ω => (onlyOne _ _ _).mp (h ω)
  rw [eq]
  simp only [conditional,integral_add hint (integrable_const _),integral_const,
    measure_univ,ENNReal.one_toReal,one_smul]
  exact gap 0 0 1 _ ((onlyOne _ _ _).mpr rfl)
end
end Pricing41
#print axioms Pricing41.featureBound
#print axioms Pricing41.family
#print axioms Pricing41.linkRegular
#print axioms Pricing41.noise
#print axioms Pricing41.onlyOne
#print axioms Pricing41.gap
#print axioms Pricing41.refutation
#print axioms Pricing41.expectedGap
