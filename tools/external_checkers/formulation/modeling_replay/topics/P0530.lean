import Mathlib
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
namespace P0530
noncomputable section
abbrev Time := ℝ≥0
abbrev I (K : ℕ) := Option (Fin K)
abbrev Vec (K : ℕ) := I K → ℝ
abbrev State (K : ℕ) := I K → ℝ≥0
abbrev Policy (K : ℕ) := State K → Vec K
structure Data (K : ℕ) where
  p : Fin K → ℝ
  eta : Vec K
  beta : Vec K
  h : Vec K
  c : Vec K
  z : State K
  r : ℝ
variable {K : ℕ}
def hi (d : Data K) : Vec K
  | none => d.beta none
  | some k => d.beta (some k) - d.p k * d.beta none
def lo (d : Data K) (i : I K) : ℝ := hi d i - d.eta i
def policyOK (d : Data K) (u : Policy K) : Prop :=
  Measurable u ∧ ∀ x i, lo d i ≤ u x i ∧ u x i ≤ hi d i

def coeff (d : Data K) (i j : I K) : ℝ :=
  (if j = i then 1 else 0) + match i with
    | none => 0
    | some k => if j = none then -(d.p k) else 0

def vectorPush (d : Data K) (y : Vec K) (i : I K) : ℝ := ∑ j, coeff d i j * y j
def componentPush (d : Data K) (y : Vec K) : Vec K
  | none => y none
  | some k => y (some k) - d.p k * y none

theorem reflection (d : Data K) (y : Vec K) (i : I K) :
    vectorPush d y i = componentPush d y i := by
  classical
  cases i with
  | none => simp [vectorPush,coeff,componentPush,ite_mul]
  | some k => simp [vectorPush,coeff,componentPush,add_mul,Finset.sum_add_distrib,ite_mul,sub_eq_add_neg]

def runMax (f : Time → ℝ) (t : Time) : ℝ := sSup ((fun s => max (-(f s)) 0) '' Icc 0 t)
def regulator (d : Data K) (x : Time → Vec K) (t : Time) : Vec K
  | none => runMax (fun s => x s none) t
  | some k => runMax (fun s => x s (some k) - d.p k * runMax (fun b => x b none) s) t

def dot (e y : Vec K) : ℝ := ∑ i, e i * y i
def brownInput (d : Data K) (w theta : Time → Vec K) (t : Time) (i : I K) : ℝ :=
  (d.z i : ℝ) + w t i - ∫ s in Icc (0:ℝ) (t:ℝ), theta s.toNNReal i

/-- Support is stated in terms of the Stieltjes measure of the continuous,
nondecreasing regulator. For a continuous nonnegative state this is equivalent
to all increments being concentrated on its closed zero face. -/
def regulatorOK (z : Time → State K) (y : Time → Vec K)
    (inc : (Time → ℝ) → Measure Time) : Prop :=
  ∀ i, y 0 i = 0 ∧ Continuous (fun t => y t i) ∧ Monotone (fun t => y t i) ∧
    inc (fun t => y t i) {t | 0 < z t i} = 0

def refPath (d : Data K) (u : Policy K) (w : Time → Vec K) (z : Time → State K)
    (y : Time → Vec K) (inc : (Time → ℝ) → Measure Time) : Prop :=
  z 0 = d.z ∧ regulatorOK z y inc ∧
    (∀ t, y t = regulator d (brownInput d w (fun b => u (z b))) t) ∧
    ∀ t i, (z t i : ℝ) = brownInput d w (fun b => u (z b)) t i + vectorPush d (y t) i

def namedPath (d : Data K) (u : Policy K) (w theta x : Time → Vec K) (z : Time → State K)
    (y : Time → Vec K) (inc : (Time → ℝ) → Measure Time) : Prop :=
  z 0 = d.z ∧ regulatorOK z y inc ∧ theta = (fun t => u (z t)) ∧
    x = brownInput d w theta ∧ (∀ t, y t = regulator d x t) ∧
    ∀ t i, (z t i : ℝ) = x t i + componentPush d (y t) i

theorem eliminatePaths (d : Data K) (u : Policy K) (w : Time → Vec K) (z : Time → State K)
    (y : Time → Vec K) (inc : (Time → ℝ) → Measure Time) :
    (∃ theta x, namedPath d u w theta x z y inc) ↔ refPath d u w z y inc := by
  constructor
  · rintro ⟨theta,x,z0,support,rfl,rfl,hY,hZ⟩
    exact ⟨z0,support,hY, fun t i => (reflection d (y t) i) ▸ hZ t i⟩
  · rintro ⟨z0,support,hY,hZ⟩
    exact ⟨_,_,z0,support,rfl,rfl,hY,fun t i => (reflection d (y t) i) ▸ hZ t i⟩

variable {Ω : Type*} [MeasurableSpace Ω]
def value (d : Data K) (P : Measure Ω) (theta : Ω → Time → Vec K)
    (z : Ω → Time → State K) : ℝ :=
  ∫ w, (∫ s in Ici (0:ℝ), Real.exp (-d.r*s) *
    (dot d.h (fun i => z w s.toNNReal i) + dot d.c (theta w s.toNNReal))) ∂P

/-- The given filtered stochastic basis, Brownian input and adapted state pair
are common in both direct SDE forms. This proof applies to each fixed weak
realization, hence also to existential/universal quantification over the
reference class of Brownian adapted realizations. No pathwise strong uniqueness
is needed. -/
theorem harness (d : Data K) (P : Measure Ω) (u : Policy K)
    (w : Ω → Time → Vec K) (z : Ω → Time → State K) (y : Ω → Time → Vec K)
    (inc : (Time → ℝ) → Measure Time) (v : ℝ) :
    (policyOK d u ∧ ∃ theta x : Ω → Time → Vec K,
      theta = (fun a t => u (z a t)) ∧ (∀ᵐ a ∂P, namedPath d u (w a) (theta a) (x a) (z a) (y a) inc) ∧
      value d P theta z = v) ↔
    (policyOK d u ∧ (∀ᵐ a ∂P, refPath d u (w a) (z a) (y a) inc) ∧
      value d P (fun a t => u (z a t)) z = v) := by
  constructor
  · rintro ⟨hu,theta,x,rfl,h,hv⟩
    exact ⟨hu,h.mono (fun _ hh => (eliminatePaths _ _ _ _ _ _).mp ⟨_,_,hh⟩),hv⟩
  · rintro ⟨hu,h,hv⟩
    refine ⟨hu,_,fun a => brownInput d (w a) (fun t => u (z a t)),rfl,?_,hv⟩
    filter_upwards [h] with a ha
    exact ⟨ha.1,ha.2.1,rfl,rfl,ha.2.2.1,fun t i => (reflection d (y a t) i) ▸ ha.2.2.2 t i⟩

/-- Explicit nondegenerate compulsory-routing input. At K=1 use μ0=1,a²=1,
s0²=0,s1²=1,p1=1. The printed covariance is identity and hence PD. -/
theorem singleRouteRejected :
    ((0:ℝ) < 1 ∧ (∑ _i : Fin 1, (1:ℝ)) = 1) ∧
    (∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → 0 < x*(1*x+0*y)+y*(0*x+1*y)) ∧
    (¬∃ p : Fin 1 → ℝ, (∀ i, 0 < p i ∧ p i < 1) ∧ (∑ i, p i) = 1) := by
  refine ⟨by simp,?_,?_⟩
  · intro x y h; rcases h with hx|hy
    · nlinarith [sq_pos_of_ne_zero hx,sq_nonneg y]
    · nlinarith [sq_pos_of_ne_zero hy,sq_nonneg x]
  · rintro ⟨p,hp,s⟩; have z := (hp 0).2; simp at s; linarith

theorem singleRouteCovariance :
    (1:ℝ)*(0+1)=1 ∧ -1*1*0=(0:ℝ) ∧ (1:ℝ)*(1*(1-1)+1^2*0+1*1)=1 := by norm_num
#print axioms harness
#print axioms singleRouteRejected
#print axioms singleRouteCovariance
end
end P0530
open Set MeasureTheory MeasurableSpace
open scoped ENNReal
namespace P0530Tilt
variable {Ω : Type*} [m : MeasurableSpace Ω]
def cyl (F : ℕ → MeasurableSpace Ω) : Set (Set Ω) := {A | ∃ n, @MeasurableSet Ω (F n) A}
theorem cylinderSystem (F : ℕ → MeasurableSpace Ω) (step : Monotone F) : IsPiSystem (cyl F) := by
  rintro s ⟨i,hi⟩ t ⟨j,hj⟩ _
  exact ⟨max i j, (step (le_max_left i j) _ hi).inter (step (le_max_right i j) _ hj)⟩

theorem globalLawUnique (F : ℕ → MeasurableSpace Ω) (step : Monotone F)
    (gen : m = generateFrom (cyl F)) (P Q : @Measure Ω m) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (agree : ∀ n A, @MeasurableSet Ω (F n) A → P A = Q A) : P = Q := by
  apply ext_of_generate_finite (cyl F) gen (cylinderSystem F step)
  · rintro s ⟨i,hi⟩; exact agree i s hi
  · simp

/-- If the true controlled law satisfies the proposed finite-horizon density
identities, they determine its infinite-horizon distribution uniquely. No
global Radon–Nikodym density or uniform integrability at infinity is assumed.
Obtaining the first density identity from the original Brownian SDE is a
separate multidimensional Girsanov obligation. -/
theorem normalizedObjective (F : ℕ → MeasurableSpace Ω) (step : Monotone F)
    (gen : m = generateFrom (cyl F)) (P Q W : @Measure Ω m) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (Z : ℕ → Ω → ℝ≥0∞) (cost : Ω → ℝ)
    (actual : ∀ n A, @MeasurableSet Ω (F n) A → P A = ∫⁻ w in A, Z n w ∂W)
    (stated : ∀ n A, @MeasurableSet Ω (F n) A → Q A = ∫⁻ w in A, Z n w ∂W) :
    (∫ w, cost w ∂P) = ∫ w, cost w ∂Q := by
  have same := globalLawUnique (m := m) F step gen P Q (fun n A h => (actual n A h).trans (stated n A h).symm)
  rw [same]
#print axioms normalizedObjective
end P0530Tilt
open MeasureTheory Set
open scoped BigOperators ENNReal Interval
namespace TiltIntegrability
noncomputable section
variable {ι Ω : Type} [Fintype ι]
-- D is the inverse covariance. No diagonality or one-dimensional filtration assumption is made.
def energy (D : ι → ι → ℝ) (v : ι → ℝ) := ∑ i, ∑ j, v i*D i j*v j
def cap (D : ι → ι → ℝ) (b : ι → ℝ) := ∑ i, ∑ j, b i * |D i j| * b j
theorem boxed (lo hi v : ι → ℝ) (h : ∀ i, lo i ≤ v i ∧ v i ≤ hi i) (i : ι) :
    |v i| ≤ max |lo i| |hi i| := by
  rw [abs_le]
  exact ⟨(neg_le_neg (le_max_left |lo i| |hi i|)).trans ((neg_abs_le _).trans (h i).1),
    (h i).2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
theorem bound (D : ι → ι → ℝ) (v b : ι → ℝ) (hb : ∀ i, |v i| ≤ b i) :
    energy D v ≤ cap D b := by
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  calc v i*D i j*v j ≤ |v i*D i j*v j| := le_abs_self _
    _ = |v i| * |D i j| * |v j| := by rw [abs_mul,abs_mul]
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (hb i) (abs_nonneg _)) (hb j)
      (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans (hb i)) (abs_nonneg _))
theorem finiteExponential [MeasurableSpace Ω] (p : Measure Ω) [IsProbabilityMeasure p]
    (D : ι → ι → ℝ) (lo hi : ι → ℝ) (θ : Ω → ℝ → ι → ℝ)
    (boxedClock : ∀ w t i, lo i ≤ θ w t i ∧ θ w t i ≤ hi i)
    (T : ℝ) (hT : 0 ≤ T) (integ : ∀ w, IntervalIntegrable (fun t => energy D (θ w t)) volume 0 T) :
    (∫⁻ w, ENNReal.ofReal (Real.exp ((∫ t in (0:ℝ)..T, energy D (θ w t))/2)) ∂p) < ⊤ := by
  let K := cap D (fun i => max |lo i| |hi i|)
  have path (w : Ω) : (∫ t in (0:ℝ)..T, energy D (θ w t)) ≤ T*K := by
    calc (∫ t in (0:ℝ)..T, energy D (θ w t)) ≤ ∫ _ in (0:ℝ)..T, K :=
          intervalIntegral.integral_mono_on hT (integ w) intervalIntegrable_const
            (fun t _ => bound D (θ w t) _ (boxed _ _ _ (boxedClock w t)))
      _ = T*K := by simp [smul_eq_mul]
  have approx := lintegral_mono (μ:=p) (fun w =>
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (path w) (by norm_num : (0:ℝ) ≤ 2))))
  exact lt_of_le_of_lt approx (by simp)
theorem novikovBox [MeasurableSpace Ω] (p : Measure Ω) [IsProbabilityMeasure p]
    (D : ι → ι → ℝ) (psd : ∀ v, 0 ≤ energy D v) (lo hi : ι → ℝ) (θ : Ω → ℝ → ι → ℝ)
    (box : ∀ w t i, lo i ≤ θ w t i ∧ θ w t i ≤ hi i)
    (observable : ∀ w i, Measurable (fun t => θ w t i)) (T : ℝ) (hT : 0 ≤ T) :
    (∫⁻ w, ENNReal.ofReal (Real.exp ((∫ t in (0:ℝ)..T, energy D (θ w t))/2)) ∂p) < ⊤ := by
  apply finiteExponential p D lo hi θ box T hT
  intro w
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  have hm : Measurable (fun t => energy D (θ w t)) := by
    apply Finset.measurable_sum; intro i _
    apply Finset.measurable_sum; intro j _
    exact ((observable w i).mul_const _).mul (observable w j)
  apply Measure.integrableOn_of_bounded (by simp) hm.aestronglyMeasurable
  filter_upwards [] with t
  rw [Real.norm_eq_abs,abs_of_nonneg (psd _)]
  exact bound D (θ w t) _ (boxed _ _ _ (box w t))
#print axioms novikovBox
#print axioms boxed
#print axioms bound
#print axioms finiteExponential
end
end TiltIntegrability
