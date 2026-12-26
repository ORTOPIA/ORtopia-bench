import Submission
import PlanGraph
import Mathlib.Probability.Distributions.Gaussian
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal
namespace RingExample
open WholeReference Classical
open scoped BigOperators
noncomputable section
set_option maxRecDepth 6000

def g := gaussianReal 0 1
def noise : Measure (Fin 2 → ℝ) := Measure.pi (fun _ => g)
instance gProb : IsProbabilityMeasure g := by unfold g; infer_instance
instance noiseProb : IsProbabilityMeasure noise := by unfold noise; infer_instance

theorem gCDF (t : ℝ) : g (Iic t) = gaussian 1 t := by
  let h := fun x : ℝ => Real.exp (-(x^2)/2)
  let C := (Real.sqrt (2 * Real.pi))⁻¹
  have he : gaussianPDFReal 0 1 = (fun x => C * h x) := by
    simp [gaussianPDFReal_def, h, C]
  have hc : C * (∫ x, h x) = 1 := by
    rw [←integral_mul_left, ←he]
    exact integral_gaussianPDFReal_eq_one 0 one_ne_zero
  have hi : (∫ x, h x) ≠ 0 := by intro heq; rw [heq,mul_zero] at hc; exact zero_ne_one hc
  unfold g
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero, he, integral_mul_left]
  simp only [gaussian, one_ne_zero, if_false,div_one]
  congr 1
  change C * (∫ x in Iic t, h x) = _ / (∫ x, h x)
  apply (eq_div_iff hi).mpr
  rw [mul_right_comm, hc, one_mul]
theorem gLeft (t : ℝ) : 0 < g (Iic t) := by
  unfold g
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero]
  apply ENNReal.ofReal_pos.mpr
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ (fun x => (gaussianPDFReal_pos 0 1 x one_ne_zero).le))
    (integrable_gaussianPDFReal 0 1).integrableOn).mpr
  refine lt_of_lt_of_le ?_ (measure_mono (s := Ioo (t-1) t) ?_)
  · exact isOpen_Ioo.measure_pos volume (Set.nonempty_Ioo.mpr (by linarith))
  · intro x h
    exact ⟨(gaussianPDFReal_pos 0 1 x one_ne_zero).ne',h.2.le⟩

theorem gInt : Integrable (fun x : ℝ => x) g := by
  let f := gaussianPDFReal 0 1
  let f' := fun x => (f x).toNNReal
  have hfe : (fun x => (f' x : ℝ≥0∞)) = gaussianPDF 0 1 := by
    funext x
    rfl
  unfold g
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, ←hfe,
      integrable_withDensity_iff_integrable_smul (show Measurable f' from (measurable_gaussianPDFReal 0 1).real_toNNReal)]
  apply ((integrable_mul_exp_neg_mul_sq (show (0:ℝ)<1/2 by norm_num)).const_mul
    ((Real.sqrt (2 * Real.pi))⁻¹)).congr
  refine ae_of_all _ ?_
  intro x
  dsimp only
  rw [NNReal.smul_def]
  simp only [smul_eq_mul,f',f,Real.coe_toNNReal _ (gaussianPDFReal_pos 0 1 x one_ne_zero).le]
  simp [gaussianPDFReal_def]
  ring_nf

theorem coordInt (i : Fin 2) : Integrable (fun x : Fin 2 → ℝ => x i) noise := by
  have he : MeasurePreserving (fun x : Fin 2 → ℝ => x i) noise g := by
    refine ⟨measurable_pi_apply i,?_⟩
    ext s hs
    rw [Measure.map_apply (measurable_pi_apply i) hs]
    let a := fun j : Fin 2 => if j = i then s else univ
    have hc : (fun x : Fin 2 → ℝ => x i) ⁻¹' s = univ.pi a := by
      ext x
      simp [Set.mem_pi,a]
    rw [hc,noise,Measure.pi_pi,Fin.prod_univ_two]
    fin_cases i <;> simp [a]
  exact (he.integrable_comp gInt.aestronglyMeasurable).mpr gInt

def pathTime (x y : ℝ) (e : Fin 2 → ℝ) := min (x + e 0) (x + e 0 + (y + e 1))
theorem costInt (x y : ℝ) : Integrable (pathTime x y) noise := by
  have h := (integrable_const x (μ := noise)).add (coordInt 0)
  have q := (integrable_const y (μ := noise)).add (coordInt 1)
  apply (h.add ((q.sub q.abs).div_const 2)).congr
  refine ae_of_all _ ?_
  intro e
  change x+e 0 + ((y+e 1)-|y+e 1|)/2 = min _ _
  rw [min_def]
  split
  · rw [abs_of_nonneg (show 0 ≤ y+e 1 by linarith)]
    ring
  · rw [abs_of_nonpos (show y+e 1 ≤ 0 by linarith)]
    ring

theorem strictTime {y z : ℝ} (x : ℝ) (hyz : y < z) :
    (∫ e, pathTime x y e ∂noise) < (∫ e, pathTime x z e ∂noise) := by
  let f := fun e => pathTime x z e - pathTime x y e
  have hn : 0 ≤ f := by
    intro e
    exact sub_nonneg.mpr (min_le_min le_rfl (by linarith))
  have hp : 0 < noise (Function.support f) := by
    let s := fun _ : Fin 2 => Iic (-z-1)
    refine lt_of_lt_of_le ?_ (measure_mono (s := univ.pi s) ?_)
    · unfold noise
      rw [Measure.pi_pi]
      rw [Fin.prod_univ_two]
      exact ENNReal.mul_pos (gLeft _).ne' (gLeft _).ne'
    · intro e he
      have h : e 1 ≤ -z-1 := he 1 (mem_univ _)
      change min (x+e 0) (x+e 0+(z+e 1)) - min (x+e 0) (x+e 0+(y+e 1)) ≠ 0
      rw [min_eq_right (by linarith),min_eq_right (by linarith)]
      linarith
  have h := (integral_pos_iff_support_of_nonneg hn ((costInt x z).sub (costInt x y))).mpr hp
  change 0 < ∫ e, pathTime x z e - pathTime x y e ∂noise at h
  rw [integral_sub (costInt x z) (costInt x y)] at h
  exact sub_pos.mp h
#print axioms strictTime
abbrev p : Parameter := ⟨2,2,1,1,2,fun r => if r.val=0 then 1 else 3⟩
def d : Input p where
  edge a := if a.val=0 then (0,1) else (1,0)
  od _ := (0,1)
  market _ := 0
  point _ i := if i.val % 2=0 then 0 else 1
  link _ k := if k.val % 2=0 then 0 else 1
  length _ := 1
  free _ := 1
  capacity _ := 1
  center _ := 0
  electric _ := false
  risk _ _ := 0
  demand _ _ := 3
  mu _ := 1
  siteCost _ := 1
  equipment _ := 1
  limit _ := 3
  alpha := 1/2
  maxFlow := 2
  valueTime := 1
  coCost := 0
  phi := 1
  errors := noise

def flows (b : ℝ) : Flow p := fun r _ => if r.val=0 then 3-b else b
def offer (b : ℝ) : Decision p where
  built _ := false
  units _ := 0
  active _ _ := true
  flow := flows b
  charge _ _ _ := 0

theorem legal : domain d := by
  refine ⟨?_,?_,?_,?_,?_,by norm_num [d],by norm_num [d],by norm_num [d],by norm_num [d],by change noise univ = 1; simp,?_⟩
  · intro r
    change Fin 2 at r
    fin_cases r <;> refine ⟨by decide,by decide,?_⟩
    · intro i
      change Fin 1 at i
      fin_cases i <;> decide
    · intro i
      change Fin 3 at i
      fin_cases i <;> decide
  · norm_num [d]
  · norm_num [d]
  · intro w c
    exact ⟨by norm_num [d],0,Subsingleton.elim _ _⟩
  · simp [d]
  · intro t
    let a := fun j : Fin 2 => Iic (t j)
    have hc : {e : Fin 2 → ℝ | ∀ i, e i ≤ t i} = univ.pi a := by
      ext e
      simp [Set.mem_pi,a]
      rfl
    change noise {e : Fin 2 → ℝ | ∀ i, e i ≤ t i} = ∏ j : Fin 2, gaussian (1*1) (t j)
    rw [hc,noise,Measure.pi_pi]
    simp [a,gCDF]

theorem routed (a : Plan p) (f : Flow p) (h : routes d a f) :
    f 0 0 + f 1 0 = 3 ∧ 1 ≤ f 1 0 ∧ f 1 0 ≤ 2 ∧ ∀ i j, a.active i j = true := by
  have hs := h.2 0 0
  change (∑ r : Fin 2, if (0 : Fin 1) = 0 then f r 0 else (0:ℝ)) = 3 at hs
  simp only [Fin.sum_univ_two,ite_true] at hs
  have bounds (i : Fin 2) : f i 0 ≤ 2 := by
    have u := (h.1 i 0).2
    simp only [d] at u
    split at u <;> linarith
  refine ⟨hs,by linarith [bounds 0],bounds 1,?_⟩
  intro i j
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  by_contra he
  have hh := (h.1 i 0).2
  rw [if_neg he] at hh
  change Fin 2 at i
  fin_cases i <;> simp at hh <;> linarith [bounds 0,bounds 1]

theorem shifts (a : Plan p) (ha : ∀ i j, a.active i j = true) (b : ℝ)
    (hb : 1 ≤ b) (hc : b ≤ 2) : routes d a (flows b) := by
  constructor
  · intro i j
    rw [if_pos (ha i j)]
    simp only [flows,d]
    split <;> constructor <;> linarith
  · intro w c
    have hw : w = 0 := Subsingleton.elim _ _
    subst w
    change (∑ r : Fin 2, if (0 : Fin 1) = 0 then flows b r c else (0:ℝ)) = 3
    simp [Fin.sum_univ_two,flows]

theorem contains (r a : Fin 2) : containsArc d r a ↔ r = 1 ∨ a = 0 := by
  fin_cases r <;> fin_cases a <;> unfold containsArc <;> decide

def delay (b : ℝ) := 1+(3:ℝ)/20*b^4
theorem roadValues (f : Flow p) (hs : f 0 0 + f 1 0 = 3) :
    road d f 0 0 = 3 ∧ road d f 1 0 = f 1 0 := by
  change (∑ r : Fin 2, if containsArc d r 0 then f r 0 else 0) = 3 ∧
    (∑ r : Fin 2, if containsArc d r 1 then f r 0 else 0) = f 1 0
  simp [Fin.sum_univ_two,contains,hs]

theorem travelValues (f : Flow p) (hs : f 0 0 + f 1 0 = 3) :
    travel d f 0 = delay 3 ∧ travel d f 1 = delay (f 1 0) := by
  have h0 := (roadValues f hs).1
  have h1 := (roadValues f hs).2
  have hx (a : Arc p) : travel d f a = delay (road d f a 0) := by
    have hsum : (∑ c, road d f a c) = road d f a 0 := Fin.sum_univ_one _
    simp only [travel,hsum]
    simp [d,delay]
  rw [hx,hx,h0,h1]
  exact ⟨rfl,rfl⟩

theorem minTime (f : Flow p) (hs : f 0 0 + f 1 0 = 3) (e : Fin 2 → ℝ) :
    cheapest d f 0 e = pathTime (delay 3) (delay (f 1 0)) e := by
  have hset : {r : Route p | d.market r = 0} = ({0,1} : Set (Route p)) := by
    ext r
    change Fin 2 at r
    fin_cases r <;> simp [d]
  have hx (r : Fin 2) : perceived d f e r =
      (delay 3 + e 0) + if r = 1 then (delay (f 1 0) + e 1) else 0 := by
    change (∑ i : Fin 2, if containsArc d r i then travel d f i + e i else 0) = _
    simp [Fin.sum_univ_two,contains,(travelValues f hs).1,(travelValues f hs).2]
  unfold cheapest
  rw [hset,Set.image_insert_eq,Set.image_singleton,csInf_pair,hx,hx]
  simp [pathTime,inf_eq_min]

theorem lowerVal (f : Flow p) (hs : f 0 0 + f 1 0 = 3) :
    lower d f = -(3 * ∫ e, pathTime (delay 3) (delay (f 1 0)) e ∂noise) := by
  change -(∑ w : Fin 1, ∑ _c : Fin 1, 3 * (∫ e, cheapest d f w e ∂noise)) = _
  simp only [Fin.sum_univ_one,minTime f hs]

theorem detVal (f : Flow p) (hs : f 0 0 + f 1 0 = 3) :
    deterministic d f = -(3*delay 3) := by
  change -(∑ w : Fin 1, ∑ _c : Fin 1, 3 * cheapest d f w (fun _ => 0)) = _
  have hh : 0 ≤ delay (f 1 0) := by unfold delay; positivity
  simp [Fin.sum_univ_one,minTime f hs,pathTime,min_eq_left hh,hh]

#print axioms legal
#print axioms minTime
#print axioms detVal
theorem liquid (b : ℝ) (hb : 1 ≤ b) (hc : b ≤ 2) :
    routes d (offer b).toPlan (offer b).flow :=
  shifts (offer b).toPlan (fun _ _ => rfl) b hb hc
theorem basic (b : ℝ) : design d (offer b).toPlan ∧ backward d (offer b) ∧ stable d (offer b) := by
  simp [design,d,offer,installs,backward,stable,inflow]

theorem shiftStrict (a : Plan p) (f : Flow p) (hf : routes d a f) (hh : f 1 0 < 2) :
    lower d (flows 2) < lower d f := by
  rw [lowerVal _ (routed _ _ hf).1, lowerVal _ (show flows 2 0 0 + flows 2 1 0 = 3 by norm_num [flows])]
  have h := (routed _ _ hf).2.1
  have h2 : (f 1 0)^4 < (2:ℝ)^4 := pow_lt_pow_left hh (by linarith) (by decide)
  have hz : delay (f 1 0) < delay (flows 2 1 0) := by
    change delay (f 1 0) < delay 2
    unfold delay
    linarith
  exact neg_lt_neg (mul_lt_mul_of_pos_left (strictTime _ hz) (by norm_num))

theorem refRequires (x : Decision p) (hf : (model p).feasible d x) : x.flow 1 0 = 2 := by
  have h := hf.2.1
  have h' := routed _ _ h
  refine le_antisymm h'.2.2.1 (le_of_not_gt ?_)
  intro hx
  have hr := shifts _ h'.2.2.2 2 (by norm_num) le_rfl
  exact (not_le_of_gt (shiftStrict _ _ h hx)) (hf.2.2.1 _ hr)

theorem realPossible : (model p).feasible d (offer 2) := by
  refine ⟨(basic _).1,liquid _ (by norm_num) le_rfl,?_,(basic _).2⟩
  intro f hf
  have hu := (routed _ _ hf).2.2.1
  rcases hu.eq_or_lt with h | h
  · rw [lowerVal _ (routed _ _ hf).1,h, lowerVal _ (routed _ _ (liquid 2 (by norm_num) le_rfl)).1]
    exact le_rfl
  · exact (shiftStrict _ _ hf h).le

theorem candidatePossible : (submitted p).feasible d (offer 1) := by
  refine ⟨(basic _).1,liquid _ le_rfl (by norm_num),?_,(basic _).2⟩
  intro f hf
  rw [detVal _ (routed _ _ hf).1,detVal _ (routed _ _ (liquid 1 le_rfl (by norm_num))).1]

theorem bill (x : Decision p) (hr : routes d x.toPlan x.flow) :
    expense d x = (∑ n, ((if x.built n then (1:ℝ) else 0) + x.units n)) +
      (3 * delay 3 + x.flow 1 0 * delay (x.flow 1 0)) := by
  obtain ⟨h0,h1⟩ := roadValues _ (routed _ _ hr).1
  obtain ⟨g0,g1⟩ := travelValues _ (routed _ _ hr).1
  have zero (n : Node p) : station d x n = 0 := by simp [station,inflow,d]
  have sum2 (g : Arc p → ℝ) : ∑ a, g a = g 0+g 1 := Fin.sum_univ_two _
  have sum1 (g : Kind p → ℝ) : ∑ a, g a = g 0 := Fin.sum_univ_one _
  simp only [expense,sum2,sum1,h0,h1,g0,g1,zero]
  simp [d]

theorem counterexample :
    (model p).accepts d ∧ (submitted p).accepts d ∧
    (model p).feasible d (offer 2) ∧ (submitted p).feasible d (offer 1) ∧
    ∀ x, (model p).feasible d x →
      (submitted p).value d (offer 1) + 1 ≤ (model p).value d x := by
  refine ⟨legal,legal,realPossible,candidatePossible,?_⟩
  intro x hx
  change expense d (offer 1) + 1 ≤ expense d x
  rw [bill x hx.2.1, refRequires x hx, bill _ candidatePossible.2.1]
  have hn : 0 ≤ ∑ n, ((if x.built n then (1:ℝ) else 0) + x.units n) := by
    apply Finset.sum_nonneg
    intro n _
    split <;> positivity
  norm_num [offer,flows,delay] at hn ⊢
  linarith
#print axioms counterexample
theorem exactBills :
    (submitted p).value d (offer 1) = 406/10 ∧
    (model p).value d (offer 2) = 925/20 := by
  change expense d (offer 1) = _ ∧ expense d (offer 2) = _
  rw [bill _ candidatePossible.2.1,bill _ realPossible.2.1]
  norm_num [offer,flows,delay]

theorem optima :
    (∀ x, (submitted p).feasible d x → (submitted p).value d (offer 1) ≤ (submitted p).value d x) ∧
    (∀ x, (model p).feasible d x → (model p).value d (offer 2) ≤ (model p).value d x) := by
  have hn (x : Decision p) : 0 ≤ ∑ n, ((if x.built n then (1:ℝ) else 0) + x.units n) := by
    apply Finset.sum_nonneg
    intro n _
    split <;> positivity
  constructor
  · intro x h
    change expense d (offer 1) ≤ expense d x
    rw [bill _ candidatePossible.2.1,bill x h.2.1]
    have hu := (routed _ _ h.2.1).2.1
    have hc : (1:ℝ) * delay 1 ≤ x.flow 1 0 * delay (x.flow 1 0) := by
      apply mul_le_mul hu _ (by unfold delay; positivity) (by linarith)
      unfold delay
      have hh := pow_le_pow_left (by norm_num : (0:ℝ) ≤ 1) hu 4
      linarith
    have hh := hn x
    simp [offer,flows] at hh hc ⊢
    linarith
  · intro x h
    change expense d (offer 2) ≤ expense d x
    rw [bill _ realPossible.2.1,bill x h.2.1,refRequires x h]
    have hh := hn x
    simp [offer,flows] at hh ⊢
    linarith
#print axioms exactBills
#print axioms optima
end
end RingExample

