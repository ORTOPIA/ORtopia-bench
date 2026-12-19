import Mathlib.Data.Real.EReal
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option maxHeartbeats 800000
namespace LoopDesign
open MeasureTheory Set
open scoped ENNReal
noncomputable section
def cw (x : ℝ) := ∫ z in (x-1/2)..x, ∫ _y in x..(z+1/2), (1:ℝ)
def ccw (x : ℝ) := ∫ z in x..(x+1/2), ∫ _y in (z-1/2)..x, (1:ℝ)
theorem constantLoad (x : ℝ) : cw x=1/8 ∧ ccw x=1/8 := by
  have lin (a b u:ℝ) : (∫ z in a..b, z+u) = (b^2-a^2)/2+(b-a)*u := by
    rw [intervalIntegral.integral_add (f:=fun z:ℝ=>z) (g:=fun _:ℝ=>u) (continuous_id.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),integral_id,intervalIntegral.integral_const,smul_eq_mul]
  have rev (a b u:ℝ) : (∫ z in a..b, u-z) = (b-a)*u-(b^2-a^2)/2 := by
    rw [intervalIntegral.integral_sub (g:=fun z:ℝ=>z) (f:=fun _:ℝ=>u) (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _),integral_id,intervalIntegral.integral_const,smul_eq_mul]
  constructor
  · unfold cw
    simp only [intervalIntegral.integral_const,smul_eq_mul,mul_one]
    have e : (fun z : ℝ => z+1/2-x)=(fun z=>z+(1/2-x)) := by funext; ring
    rw [e,lin]
    ring
  · unfold ccw
    simp only [intervalIntegral.integral_const,smul_eq_mul,mul_one]
    have e : (fun z : ℝ => x-(z-1/2))=(fun z=>x+1/2-z) := by funext; ring
    rw [e,rev]
    ring
theorem endpoints (x : ℝ) (hx : x∈Ico (0:ℝ) 1) :
    -1 ≤ x-(1-x)/2 ∧ x+(1-x)/2 ≤ 1 ∧ 0<1-x := by
  rcases hx with ⟨lo,hi⟩
  exact ⟨by linarith,by linarith,by linarith⟩
def observed (x y:ℝ) := (x∈Ico (-1:ℝ) 0 ∨ x∈Ico (0:ℝ) 1) ∧ (y∈Ico (-1:ℝ) 0 ∨ y∈Ico (0:ℝ) 1)
theorem triangleKnown (x z y : ℝ) (hx : x∈Ico (0:ℝ) 1)
    (lo : x-(1-x)/2 ≤ z) (ord : z≤y) (hi : y≤x+(1-x)/2) : observed z y := by
  obtain ⟨l,_,_⟩ := endpoints x hx
  have strict : x+(1-x)/2 < 1 := by linarith [hx.2]
  have h : ∀ a:ℝ, -1≤a → a<1 → a∈Ico (-1:ℝ) 0 ∨ a∈Ico (0:ℝ) 1 := by
    intro a hl hu
    by_cases e : a<0
    · exact Or.inl ⟨hl,e⟩
    · exact Or.inr ⟨le_of_not_gt e,hu⟩
  exact ⟨h z (l.trans lo) (lt_of_le_of_lt (ord.trans hi) strict),h y ((l.trans lo).trans ord) (lt_of_le_of_lt hi strict)⟩
theorem finiteDesign :
   (∀ x∈Ico (0:ℝ) 1, cw x=1/8 ∧ ccw x=1/8) ∧
   (∃ x∈Ico (0:ℝ) 1, cw x=1/8 ∧ ccw x=1/8) ∧
   (1:ℝ) ≤ 1/(1/8) ∧
   (1/8 + 1/2 + 1/4 + 0 + 0 + 0 + 2*(-1) + 0 : ℝ) = -9/8 ∧ ¬(0:ℝ)≤-1 := by
   refine ⟨fun x _ => constantLoad x,⟨0,⟨by norm_num,by norm_num⟩,constantLoad 0⟩,?_,?_,?_⟩ <;> norm_num
def spacing (x : ℝ) := 1-x
theorem divergentStops : ¬ IntegrableOn (fun x : ℝ => (spacing x)⁻¹) (Ico 0 1) := by
  intro hInt
  have hI : IntervalIntegrable (fun x : ℝ => (spacing x)⁻¹) volume 0 1 := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    exact (integrableOn_Icc_iff_integrableOn_Ioc.mp (integrableOn_Icc_iff_integrableOn_Ico.mpr hInt))
  have hi := hI.comp_sub_left 1
  simp [spacing] at hi
theorem constantBay (x z y : ℝ) (hx : x∈Ico (0:ℝ) 1)
    (lo : x-1/8 ≤ z) (ord : z≤y) (hi : y≤x+1/8) :
    (z∈Ico (-1:ℝ) 1 ∧ y∈Ico (-1:ℝ) 1) ∨ (z∈Ico (0:ℝ) 2 ∧ y∈Ico (0:ℝ) 2) := by
  by_cases e : x≤1/2
  · left
    exact ⟨⟨by linarith [hx.1],by linarith⟩,⟨by linarith [hx.1],by linarith⟩⟩
  · right
    have e' := lt_of_not_ge e
    exact ⟨⟨by linarith,by linarith [hx.2]⟩,⟨by linarith,by linarith [hx.2]⟩⟩
theorem finiteComponents :
    (∫ _x in (0:ℝ)..1, (2:ℝ)*(1/4)/(4*1))=1/8 ∧
    ((2*1-1)*1*(1/2)/2+(2*1-1)*1*(1/2)/2 : ℝ)=1/2 ∧
    (∫ x in (0:ℝ)..1, (cw x + ccw x)*1) = 1/4 ∧
    (∫ _x in (0:ℝ)..1, ((1/4:ℝ)⁻¹))=4 := by
    have c1 (x : ℝ) := (constantLoad x).1
    have c2 (x : ℝ) := (constantLoad x).2
    simp only [c1,c2,intervalIntegral.integral_const,smul_eq_mul]
    norm_num
#print axioms finiteComponents
#print axioms constantBay
#print axioms finiteDesign
#print axioms constantLoad
#print axioms triangleKnown
#print axioms divergentStops
end
end LoopDesign

namespace LoopBoundary
open MeasureTheory Set LoopDesign
open scoped ENNReal
noncomputable section
def domain : Set ℝ := Ico 0 1
def stopCount : ℝ≥0∞ := ∫⁻ x in domain, ENNReal.ofReal ((spacing x)⁻¹)
theorem countInfinite : stopCount = ⊤ := by
  have hnn : 0 ≤ᵐ[volume.restrict domain] (fun x : ℝ => (spacing x)⁻¹) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ico] with x hx
    change 0 ≤ (1-x)⁻¹
    exact inv_nonneg.mpr (sub_nonneg.mpr (le_of_lt hx.2))
  have hm : Measurable (fun x : ℝ => (spacing x)⁻¹) := (measurable_const.sub measurable_id).inv
  by_contra h
  have hi : HasFiniteIntegral (fun x : ℝ => (spacing x)⁻¹) (volume.restrict domain) :=
    (hasFiniteIntegral_iff_ofReal hnn).2 (lt_top_iff_ne_top.mpr h)
  exact divergentStops ⟨hm.aestronglyMeasurable,hi⟩

-- Rates are a signed finite vector. Only the stop-infrastructure term diverges.
theorem boundaryPassengerCost :
  (∫ x in (0:ℝ)..1, (spacing x)/2) = 1/4 ∧
  (∫ x in (0:ℝ)..1, cw x + ccw x) = 1/4 ∧
  ((2*1-1)*1*(1/2)/2+(2*1-1)*1*(1/2)/2 : ℝ)=1/2 := by
  have k (x:ℝ) := (constantLoad x).1
  have j (x:ℝ) := (constantLoad x).2
  constructor
  · simp only [spacing, div_eq_mul_inv,intervalIntegral.integral_mul_const]
    rw [intervalIntegral.integral_sub (f:=fun _ : ℝ => (1:ℝ)) (g:=fun x:ℝ => x) (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _),intervalIntegral.integral_const,integral_id]
    norm_num
  · simp only [k,j,intervalIntegral.integral_const,smul_eq_mul]
    norm_num

theorem explicitDomain :
  (∀ x ∈ domain, 0 < spacing x ∧ cw x = 1/8 ∧ ccw x = 1/8) ∧
  (∃ x ∈ domain, cw x = 1/8 ∧ ccw x = 1/8) ∧
  (1:ℝ) ≤ 1/(1/8) ∧ Continuous spacing ∧
  stopCount = ⊤ ∧ ¬ IntegrableOn (fun x => (spacing x)⁻¹) domain := by
  refine ⟨fun x h => ⟨sub_pos.mpr h.2, constantLoad x⟩,⟨0,⟨by norm_num,by norm_num⟩,constantLoad 0⟩,by norm_num,
    continuous_const.sub continuous_id, countInfinite,divergentStops⟩

-- Positive finite passenger costs (1 in total) and a strictly negative finite unit tariff.
-- The original signed expression is determinate on the extended-real convention.
theorem negativeCost :
   (1:EReal) + (-1:EReal) * ((stopCount:EReal)) = ⊥ ∧
   (∀ r:ℝ, (r:EReal) ≠ (1:EReal) + (-1:EReal) * ((stopCount:EReal))) := by
  rw [countInfinite]
  norm_num
-- Each specified positive slope tolerance admits the same singular design at arbitrarily
-- small absolute spatial variation; the printed data impose no relative derivative bound.
theorem arbitrarilyGentle (k : ℝ) (hk : 0 < k) :
    (∀ x y, |k*spacing x-k*spacing y| = k*|x-y|) ∧
    (∀ x ∈ domain, 0 < k*spacing x) ∧
    ¬ IntegrableOn (fun x : ℝ => (k*spacing x)⁻¹) domain := by
  refine ⟨?_,?_,?_⟩
  · intro x y
    have he : k*spacing x-k*spacing y = -(k*(x-y)) := by unfold spacing; ring
    rw [he,abs_neg,abs_mul,abs_of_pos hk]
  · intro x hx
    exact mul_pos hk (sub_pos.mpr hx.2)
  · intro hf
    apply divergentStops
    have hmul := hf.const_mul k
    have he : (fun x : ℝ => k * (k * spacing x)⁻¹) = (fun x => (spacing x)⁻¹) := by
      funext x
      rw [mul_inv_rev, mul_left_comm, mul_inv_cancel hk.ne', mul_one]
    rw [he] at hmul
    exact hmul

#print axioms arbitrarilyGentle
#print axioms countInfinite
#print axioms explicitDomain
#print axioms boundaryPassengerCost
#print axioms negativeCost
end
end LoopBoundary
