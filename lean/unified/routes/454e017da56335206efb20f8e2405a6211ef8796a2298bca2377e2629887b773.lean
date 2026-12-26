import Proof
-- status: counter
-- scope: 只区别零测集上的标价。两点市场下负价只发生在零概率事件，逐点图不等价，不否定几乎处处同一策略。
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
open WholeReference
open scoped BigOperators
noncomputable section
open MeasureTheory Set Contract Classical
open scoped ENNReal
abbrev par : Parameter := ⟨ℝ,inferInstance⟩
def mu : Measure ℝ := (2:ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2:ℝ≥0∞)⁻¹ • Measure.dirac 1
def data : Input par := ⟨mu,fun _ w => max w 0,fun w => |w|,fun _ => 0,fun _ w => max w 0,1,0,0,1⟩
def offer : Plan par := ⟨fun w => 2-2*max w 0,0⟩
theorem seen (t : ℝ) (ht : 0 ≤ t) :
    @Measurable ℝ ℝ (history data t) _ (fun w => max w 0) := by
  rw [measurable_iff_comap_le]
  exact le_iSup (fun j : {u : ℝ // 0 ≤ u ∧ u ≤ t} =>
          MeasurableSpace.comap (data.market j.val) inferInstance) ⟨0,le_rfl,ht⟩
theorem finite (f : ℝ → ℝ) : Integrable f mu := by
  have g (z : ℝ) : Integrable f (Measure.dirac z) := by
    apply (integrable_const (f z)).congr
    rw [Filter.EventuallyEq,ae_iff]
    simp [Measure.dirac_apply]
  exact ((g 0).smul_measure (by norm_num)).add_measure ((g 1).smul_measure (by norm_num))
theorem total : (2:ℝ≥0∞)⁻¹ + 2⁻¹ = 1 := by
  simpa using ENNReal.add_halves (1:ℝ≥0∞)
theorem good : validInput data := by
  refine ⟨⟨?_⟩,by norm_num[data],le_rfl,by norm_num[data],by norm_num[data],
    fun w => abs_nonneg _, continuous_abs.measurable,finite _,?_,?_,?_,?_⟩
  · change mu univ = 1
    simpa [mu] using total
  · intro h
    have ee : @MeasurableSet ℝ (history data 1) (data.size ⁻¹' Iic (0:ℝ)) := h measurableSet_Iic
    have incl : history data 1 ≤ MeasurableSpace.comap (fun w : ℝ => max w 0) Real.measurableSpace :=
      iSup_le fun _ => le_rfl
    obtain ⟨U,_,hU⟩ := incl _ ee
    have ht : (0:ℝ) ∈ data.size ⁻¹' Iic (0:ℝ) := by simp [data]
    rw [← hU] at ht
    have h1 : (-1:ℝ) ∈ (fun w : ℝ => max w 0) ⁻¹' U := by
      simpa [max_def] using ht
    rw [hU] at h1
    norm_num [data] at h1
  · intro t ht _
    refine ⟨seen t ht,finite _,fun _ => le_max_right _ _,?_,measurable_id.max measurable_const,finite _⟩
    intro a _
    apply integral_congr_ae
    apply ae_mono Measure.restrict_le_self
    change ∀ᵐ w ∂mu, max w 0 = |w|
    rw [ae_iff]
    norm_num [data,mu,Measure.dirac_apply]
  · exact fun _ _ _ _ _ => ⟨le_rfl,fun _ _ => rfl⟩
  · intro indep
    let E := Set.Iic (0:ℝ)
    have he : @MeasurableSet ℝ (history data data.finish) E :=
      by
        have e := seen 1 (by norm_num) (measurableSet_Iic (a:=(0:ℝ)))
        simpa [Set.preimage,Set.Iic,E] using e
    have e := indep E he E measurableSet_Iic
    have val : data.law E = (2:ℝ≥0∞)⁻¹ := by simp [data,mu,E,Measure.dirac_apply]
    have val2 : data.law (data.size ⁻¹' E) = (2:ℝ≥0∞)⁻¹ := by simp [data,mu,E,Measure.dirac_apply]
    have val3 : data.law (E ∩ data.size ⁻¹' E) = (2:ℝ≥0∞)⁻¹ := by simp [data,mu,E,Measure.dirac_apply]
    rw [val3,val,val2] at e
    have h := congrArg ENNReal.toReal e
    norm_num [ENNReal.toReal_mul,ENNReal.toReal_inv] at h
theorem yes : (submitted par).feasible data offer := by
  apply (Contract.raw _ _).mpr
  refine ⟨⟨le_rfl,?_,(menu _ _).mpr ?_⟩,?_⟩
  · change mu {w : ℝ | 2 - 2*max w 0 < 0} = 0
    norm_num [mu,Measure.dirac_apply]
  · exact measurable_const.sub (measurable_const.mul (seen 0 le_rfl))
  · intro a ha
    apply (budget data good offer a ((gen ..).mp ha)).mpr
    change (∫ w in a,payment data offer w ∂mu) ≤ ∫ _ in a,(0:ℝ) ∂mu
    rw [integral_zero]
    apply integral_nonpos_of_ae
    apply (ae_mono Measure.restrict_le_self)
    change ∀ᵐ w ∂mu, payment data offer w ≤ 0
    rw [ae_iff]
    norm_num [mu,Measure.dirac_apply,payment,data,offer,ordered]

theorem R14 : ¬∀ p:GParam,PlanGraph.Equivalent (model p) (submitted p) := by
  intro e
  obtain ⟨x,h,hp,_⟩ := ((e par).2 data good offer _).mpr ⟨offer,yes,rfl,rfl⟩
  change x=offer at hp
  subst x
  have q := h.2.1 (2:ℝ)
  norm_num [offer] at q
end
#print axioms R14
#check R14

