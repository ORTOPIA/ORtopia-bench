import HLayer
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Measure.WithDensity
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace H19
attribute [local instance] msT brT
set_option autoImplicit false
set_option maxHeartbeats 1300000
theorem densityMeasure (a b : ℝ) (ha : 0 ≤ a) (_hab : a ≤ b) :
    ((volume : Measure C).map wait).restrict (Set.Ioc a b) =
    ((volume : Measure ℝ).restrict (Set.Ioc a b)).withDensity
      (fun x => ENNReal.ofReal (Real.exp (-x))) := by
  let ν := (volume : Measure C).map wait
  have dist (y : ℝ) (hy : 0 ≤ y) : ν (Iic y) = ENNReal.ofReal (1 - Real.exp (-y)) := by
    dsimp only [ν]
    rw [Measure.map_apply wm measurableSet_Iic]
    change volume {v : C | wait v ≤ y} = _
    rw [expo];simp [waitCDF,hy.not_lt]
  have piece (y : ℝ) (hy : a ≤ y) :
      ν (Ioc a y) = ∫⁻ x in Ioc a y, ENNReal.ofReal (Real.exp (-x)) := by
    have e : Ioc a y = Iic y \ Iic a := by
      ext x; simp [and_comm]
    have ne : ν (Iic a) ≠ ∞ := by rw [dist a ha];exact ENNReal.ofReal_ne_top
    have z : ν (Ioc a y) = ENNReal.ofReal (Real.exp (-a) - Real.exp (-y)) := by
      rw [e,measure_diff (Iic_subset_Iic.mpr hy) measurableSet_Iic ne,dist y (ha.trans hy),dist a ha,
        ← ENNReal.ofReal_sub _ (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)))]
      congr 1;ring
    have ci : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Ioc a y) :=
      (Real.continuous_exp.comp continuous_id.neg).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [z,← ofReal_integral_eq_lintegral_ofReal ci
      (eventually_of_forall fun x => (Real.exp_pos (-x)).le)]
    rw [← intervalIntegral.integral_of_le hy]
    have w := intervalIntegral.integral_comp_sub_left (a:=a) (b:=y) Real.exp 0
    simp only [zero_sub,integral_exp] at w
    rw [w]
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.restrict_apply measurableSet_Iic,withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic]
  have e : Iic x ∩ Ioc a b = Ioc a (min b x) := by
    ext t; simp [and_left_comm,and_comm,and_assoc]
  rw [e]
  rcases le_total a (min b x) with h|h
  · exact piece _ h
  · simp [Ioc_eq_empty_of_le h]

def mute (k : ℕ) (v : T) : T := fun j => if j = k then 0 else v j
theorem mute_off (k : ℕ) (v : T) (j : ℕ) (hj : j ≠ k) :
    mute k v j = v j := if_neg hj
theorem mmute (k : ℕ) : Measurable (mute k) := by
  suffices h : Continuous (mute k) from h.measurable
  apply continuous_pi
  intro j
  by_cases hj : j = k
  · subst j
    simpa [mute] using (continuous_const : Continuous (fun _ : T => (0 : C)))
  · simp only [mute_off k _ _ hj]
    exact continuous_apply j
theorem fixedAway (k : ℕ) (P : Set T) (h : Away k P) (v : T) :
    mute k v ∈ P ↔ v ∈ P := h _ _ (mute_off k v)
theorem awayMute (k : ℕ) (P : Set T) : Away k (mute k ⁻¹' P) := by
  intro v w he
  have e : mute k v = mute k w := by
    funext j
    by_cases hj : j = k
    · subst j; simp [mute]
    · rw [mute_off _ _ _ hj,mute_off _ _ _ hj,he j hj]
  simp [e]
def coordinateJoint (k : ℕ) (v : T) := (delay v k, mute k v)
theorem mjoint (k : ℕ) : Measurable (coordinateJoint k) := (md k).prod_mk (mmute k)

theorem joint_eq (k : ℕ) :
    base.map (coordinateJoint k) = ((volume : Measure C).map wait).prod (base.map (mute k)) := by
  symm
  apply Measure.prod_eq
  intro A B ha hb
  rw [Measure.map_apply (mjoint k) (ha.prod hb),Measure.map_apply wm ha,
    Measure.map_apply (mmute k) hb,mul_comm,← one _ _ _ (awayMute k B) (wm ha)]
  congr 1
  ext v
  exact and_comm
theorem separated (k : ℕ) (a b : ℝ) (F : ℝ → T → Prop)
    (hm : MeasurableSet {z : ℝ × T | F z.1 z.2})
    (away : ∀ t, Away k {v : T | F t v}) :
    base {v | delay v k ∈ Set.Ioc a b ∧ F (delay v k) v} =
      ∫⁻ u in Set.Ioc a b, base {v | F u v} ∂((volume : Measure C).map wait) := by
  let S := {z : ℝ × T | z.1 ∈ Ioc a b ∧ F z.1 z.2}
  have ms : MeasurableSet S := (measurable_fst measurableSet_Ioc).inter hm
  have eq : {v | delay v k ∈ Set.Ioc a b ∧ F (delay v k) v} = coordinateJoint k ⁻¹' S := by
    ext v
    exact and_congr_right (fun _ => (fixedAway k _ (away (delay v k)) v).symm)
  rw [eq,← Measure.map_apply (mjoint k) ms,joint_eq,Measure.prod_apply ms,
    ← lintegral_indicator _ measurableSet_Ioc]
  apply lintegral_congr
  intro u
  have sec : Measurable (Prod.mk u : T → ℝ × T) := measurable_const.prod_mk measurable_id
  rw [Measure.map_apply (mmute k) (ms.preimage sec)]
  by_cases h : u ∈ Ioc a b
  · rw [indicator_of_mem h]
    congr 1
    ext v
    exact (and_iff_right h).trans (fixedAway k _ (away u) v)
  · rw [indicator_of_not_mem h]
    have z : mute k ⁻¹' (Prod.mk u ⁻¹' S) = ∅ :=
      eq_empty_of_forall_not_mem (fun v hv => h hv.1)
    rw [z,measure_empty]

theorem splitMeasure (k : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    (F : ℝ → T → Prop) (hm : MeasurableSet {z : ℝ × T | F z.1 z.2})
    (away : ∀ t, Away k {v : T | F t v}) :
    (base {v | delay v k ∈ Set.Ioc a b ∧ F (delay v k) v}).toReal =
      ∫ u in a..b, Real.exp (-u) * (base {v | F u v}).toReal := by
  let f : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal (Real.exp (-u))
  let g : ℝ → ℝ≥0∞ := fun u => base {v | F u v}
  have mf : Measurable f := measurable_id.neg.exp.ennreal_ofReal
  have mg : Measurable g := by
    let G : ℝ → T → ℝ≥0∞ := fun t => Set.indicator {v : T | F t v} 1
    have mG : Measurable (Function.uncurry G) := by
      have e : Function.uncurry G = Set.indicator {z : ℝ × T | F z.1 z.2} 1 := by
        ext z : 1
        by_cases h : F z.1 z.2
        · simp [Function.uncurry,G,h]
        · simp [Function.uncurry,G,h]
      rw [e]
      exact measurable_const.indicator hm
    have e : g = fun t => ∫⁻ v, G t v ∂base := by
      funext t
      exact (lintegral_indicator_one (hm.preimage
        (measurable_const.prod_mk measurable_id : Measurable (Prod.mk t : T → ℝ × T)))).symm
    rw [e]
    exact Measurable.lintegral_prod_right mG
  rw [intervalIntegral.integral_of_le hab,separated _ _ _ _ hm away,densityMeasure a b ha hab,
    lintegral_withDensity_eq_lintegral_mul _ mf mg]
  have fin : ∀ᵐ t ∂(volume.restrict (Ioc a b)), (f*g) t < ⊤ :=
    eventually_of_forall (fun t => ENNReal.mul_lt_top ENNReal.ofReal_ne_top (measure_ne_top base _))
  refine Eq.trans (integral_toReal (f := f*g) (mf.mul mg).aemeasurable fin).symm ?_
  apply integral_congr_ae
  refine eventually_of_forall (fun t => ?_)
  exact ENNReal.toReal_mul.trans (congrArg (· * (g t).toReal)
    (ENNReal.toReal_ofReal (Real.exp_pos (-t)).le))
end H19
end
#print axioms H19.splitMeasure
#check H19.splitMeasure


