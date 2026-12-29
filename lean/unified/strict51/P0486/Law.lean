import Fragment
import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
open MeasureTheory WholeReference Set Filter
open scoped ENNReal BigOperators Topology
noncomputable section

namespace RailLaw486
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4500

def markCDF (v : ℝ) := min 1 (max 0 (v/2))
def wait (t : ℝ) := 1 - Real.exp (-4 * max 0 t)

theorem wait_eq (t : ℝ) : wait t = waitCDF 4 t := by
  by_cases h : t < 0
  · simp [wait,waitCDF,h,max_eq_left h.le]
  · simp [wait,waitCDF,h,max_eq_right (not_lt.mp h)]

theorem mark_mono : Monotone markCDF := by
  intro a b hab
  exact min_le_min le_rfl (max_le_max le_rfl (by linarith : a / 2 ≤ b / 2))

def marks : StieltjesFunction ℝ where
  toFun := markCDF
  mono' := mark_mono
  right_continuous' := by
    intro x
    have h : Continuous markCDF :=
      continuous_const.min (continuous_const.max (continuous_id.div_const 2))
    exact h.continuousWithinAt

def gaps : StieltjesFunction ℝ where
  toFun := wait
  mono' := by
    intro a b hab
    have h := max_le_max (le_refl (0 : ℝ)) hab
    exact sub_le_sub_left (Real.exp_le_exp.mpr (by linarith : -4 * max 0 b ≤ -4 * max 0 a)) 1
  right_continuous' := by
    intro x
    have hm : Continuous (fun t : ℝ => max 0 t) := continuous_const.max continuous_id
    have hn : Continuous (fun t : ℝ => -4 * max 0 t) := continuous_const.mul hm
    have h : Continuous wait := continuous_const.sub (Real.continuous_exp.comp hn)
    exact h.continuousWithinAt

theorem marksBot : Tendsto marks atBot (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_le_atBot (0:ℝ)] with a ha
  change 0 = markCDF a
  norm_num [markCDF,max_eq_left (by linarith : a/2 ≤ 0)]

theorem marksTop : Tendsto marks atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (2:ℝ)] with a ha
  change 1 = markCDF a
  unfold markCDF
  exact (min_eq_left (le_max_of_le_right (by linarith : 1 ≤ a/2))).symm

theorem gapsBot : Tendsto gaps atBot (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_le_atBot (0:ℝ)] with a ha
  change 0 = wait a
  simp [wait,max_eq_left ha]

theorem gapsTop : Tendsto gaps atTop (𝓝 1) := by
  have h : Tendsto (fun a : ℝ => -4*a) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (by norm_num : (-4:ℝ)<0) tendsto_id
  have hh : Tendsto (fun a : ℝ => 1 - Real.exp (-4*a)) atTop (𝓝 (1-0)) :=
    tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp h)
  rw [sub_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with a ha
  change 1 - Real.exp (-4 * a) = wait a
  simp [wait,max_eq_right ha]

local instance markProb : IsProbabilityMeasure marks.measure :=
  marks.isProbabilityMeasure marksBot marksTop
local instance gapProb : IsProbabilityMeasure gaps.measure :=
  gaps.isProbabilityMeasure gapsBot gapsTop

abbrev Pair := ℝ × ℝ
def pairLaw : Measure Pair := gaps.measure.prod marks.measure
local instance pairProb : IsProbabilityMeasure pairLaw := by unfold pairLaw; infer_instance

def fam (I : Finset ℕ) : Measure (↥I → Pair) :=
  Measure.pi (fun _ : ↥I => pairLaw)
local instance famProb (I : Finset ℕ) : IsProbabilityMeasure (fam I) := by
  unfold fam; infer_instance

theorem proj : IsProjectiveMeasureFamily (α := fun _ : ℕ => Pair) fam := by
  intro I J h
  unfold fam
  apply Measure.pi_eq
  intro sets hm
  have hmeas : MeasurableSet (univ.pi sets) :=
    (measurableSet_pi (countable_univ : (Set.univ : Set (↥J)).Countable)).mpr
      (Or.inl (fun i _ => hm i))
  have hpr : Measurable (Finset.restrict₂ (π := fun _ : ℕ => Pair) h) :=
    Finset.measurable_restrict₂ h
  rw [Measure.map_apply hpr hmeas]
  let e : ↥J ↪ ↥I := ⟨fun j => ⟨j.1,h j.2⟩,fun j k h0 => Subtype.ext (congrArg (fun t : ↥I => t.1) h0)⟩
  let B : ↥I → Set Pair := fun i => if z : i.1 ∈ J then sets ⟨i.1,z⟩ else univ
  have eq : Finset.restrict₂ (π := fun _ : ℕ => Pair) h ⁻¹' (univ.pi sets) =
      (↑(Finset.univ.map e) : Set (↥I)).pi B := by
    ext w
    constructor
    · intro hw
      apply Set.mem_pi.mpr
      intro i hi
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
      have hb : B (e j) = sets j := dite_eq_left j.2
      rw [hb]
      exact Set.mem_pi.mp hw j (mem_univ _)
    · intro hw
      apply Set.mem_pi.mpr
      intro j _
      have hh := Set.mem_pi.mp hw (e j) (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)
      have hb : B (e j) = sets j := dite_eq_left j.2
      rw [hb] at hh
      exact hh
  rw [eq, Measure.pi_pi_finset, Finset.prod_map]
  apply Finset.prod_congr rfl
  intro j _
  have hb : B (e j) = sets j := dite_eq_left j.2
  rw [hb]

def law : Measure WholeReference.Path := projectiveLimit fam proj
local instance lawProb : IsProbabilityMeasure law :=
  isProbabilityMeasure_projectiveLimit proj

theorem finite (S : Finset ℕ) (B : ℕ → Set Pair) (hm : ∀ i, MeasurableSet (B i)) :
    law { w | ∀ i ∈ S, w i ∈ B i } = ∏ i ∈ S, pairLaw (B i) := by
  let E := (Set.univ : Set (↥S)).pi (fun i => B i.1)
  have hE : MeasurableSet E :=
    (measurableSet_pi (countable_univ : (Set.univ : Set (↥S)).Countable)).mpr
      (Or.inl (fun i _ => hm i.1))
  have hc : { w : WholeReference.Path | ∀ i ∈ S, w i ∈ B i } =
      Finset.restrict (π := fun _ : ℕ => Pair) S ⁻¹' E := by
    ext w
    constructor
    · intro hw
      exact Set.mem_pi.mpr fun i _ => hw i.1 i.2
    · intro hw i hi
      exact Set.mem_pi.mp hw ⟨i,hi⟩ (mem_univ _)
  have hmarg : Measure.map (Finset.restrict (π := fun _ : ℕ => Pair) S) law = fam S :=
    isProjectiveLimit_projectiveLimit proj S
  rw [hc, ← Measure.map_apply S.measurable_restrict hE, hmarg]
  unfold E fam
  rw [Measure.pi_pi]
  exact (Finset.prod_subtype S (p := fun i => i ∈ S) (fun i => Iff.rfl)
    (fun i => pairLaw (B i))).symm

theorem gapEvent (k : ℕ) (t : ℝ) :
    law {w | (w k).1 ≤ t} = ENNReal.ofReal (wait t) := by
  let B := (Iic t) ×ˢ (univ : Set ℝ)
  have hb : MeasurableSet B := measurableSet_Iic.prod MeasurableSet.univ
  have h := finite {k} (fun _ => B) (fun _ => hb)
  have h2 : pairLaw B = ENNReal.ofReal (wait t) := by
    unfold pairLaw B
    rw [Measure.prod_prod,measure_univ,mul_one, gaps.measure_Iic gapsBot,sub_zero]
    rfl
  simpa [h2,B,Set.mem_Iic] using h

theorem cylinders (S : Finset ℕ) (a b : ℕ → ℝ) :
    law {w | ∀ k ∈ S, (w k).1 ≤ a k ∧ (w k).2 ≤ b k} =
       ∏ k ∈ S, ENNReal.ofReal (waitCDF 4 (a k) * markCDF (b k)) := by
  let B : ℕ → Set Pair := fun k => Iic (a k) ×ˢ Iic (b k)
  have hb : ∀ k, MeasurableSet (B k) := fun _ => measurableSet_Iic.prod measurableSet_Iic
  change law {w | ∀ k ∈ S, w k ∈ B k} = _
  rw [finite S B hb]
  apply Finset.prod_congr rfl
  intro i _
  have hp : 0 ≤ markCDF (b i) := le_min zero_le_one (le_max_left _ _)
  unfold B pairLaw
  rw [Measure.prod_prod, gaps.measure_Iic gapsBot, marks.measure_Iic marksBot,
      sub_zero, sub_zero, ENNReal.ofReal_mul' hp, ← wait_eq]
  rfl

theorem posGaps : ∀ᵐ w ∂law, ∀ k, 0 < (w k).1 := by
  apply ae_all_iff.mpr
  intro k
  rw [ae_iff]
  simp only [not_lt, gapEvent, wait, max_self, mul_zero, Real.exp_zero, sub_self, ENNReal.ofReal_zero]

theorem longGap : ∀ᵐ w ∂law, ∃ k, 1 < (w k).1 := by
  let B : Set Pair := Iic 1 ×ˢ (univ : Set ℝ)
  have hb : MeasurableSet B := measurableSet_Iic.prod MeasurableSet.univ
  have hval : pairLaw B = ENNReal.ofReal (wait 1) := by
    unfold pairLaw B
    rw [Measure.prod_prod, measure_univ, mul_one, gaps.measure_Iic gapsBot, sub_zero]
    rfl
  have h1 : pairLaw B < 1 := by
    rw [hval, ENNReal.ofReal_lt_one]
    exact sub_lt_self 1 (Real.exp_pos _)
  rw [ae_iff]
  apply le_zero_iff.mp
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h1)
  intro n
  have hc := finite (Finset.range n) (fun _ => B) (fun _ => hb)
  rw [Finset.prod_const, Finset.card_range] at hc
  rw [← hc]
  apply measure_mono
  intro w hw k _
  exact ⟨not_lt.mp (fun h => hw ⟨k,h⟩), mem_univ _⟩

theorem finiteArrivals :
    ∀ᵐ w ∂law, (∀ k, 0 < (w k).1) ∧ ∃ k, 1 < arrival w k := by
  filter_upwards [posGaps,longGap] with w hw he
  obtain ⟨k,hk⟩ := he
  refine ⟨hw,k,hk.trans_le ?_⟩
  exact Finset.single_le_sum (f := fun i => (w i).1) (fun i _ => (hw i).le)
      (Finset.mem_range.mpr (Nat.lt_succ_self k))

end RailLaw486
end
