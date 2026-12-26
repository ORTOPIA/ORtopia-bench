"""Analytic test inputs with Lean proofs of the reference admission predicates.

These only guide the search for a counterexample. They impose no constraint
on the submitted model and do not establish equivalence.
"""


def custom(pid: str):
    """Return a parameter, input and proof script, or None for generic search."""
    return _CASES.get(pid)


_CASES = {
    # Forecast agrees with size almost surely. Their distinct values at the null
    # outcome separate measurability in the original, uncompleted filtration.
    "P0455": (
        "⟨Fin 3,⊤⟩",
        "⟨((1:ENNReal)/2) • MeasureTheory.Measure.dirac (0:Fin 3) + ((1:ENNReal)/2) • MeasureTheory.Measure.dirac (1:Fin 3), fun _ w => if w.val=1 then 1 else 0, fun w => (w.val:ℝ), fun _ => 0, fun _ w => if w.val=1 then 1 else 0, 2,1,4,1⟩",
        """
let f : Fin 3 → ℝ := fun w => if w.val=1 then 1 else 0
let g : Fin 3 → ℝ := fun w => (w.val:ℝ)
let μ := ((1:ENNReal)/2) • MeasureTheory.Measure.dirac (0:Fin 3) + ((1:ENNReal)/2) • MeasureTheory.Measure.dirac (1:Fin 3)
have prob : MeasureTheory.IsProbabilityMeasure μ := by
  constructor
  simpa [μ,MeasureTheory.Measure.add_apply,MeasureTheory.Measure.smul_apply] using ENNReal.add_halves (1:ENNReal)
have integrable : ∀ F : Fin 3 → ℝ, MeasureTheory.Integrable F μ := by
  intro F
  have h : ∀ v : Fin 3, MeasureTheory.Integrable F (MeasureTheory.Measure.dirac v) := by
    intro v
    apply (MeasureTheory.integrable_const (μ:=MeasureTheory.Measure.dirac v) (F v)).congr
    simp [MeasureTheory.ae_dirac_eq,Filter.EventuallyEq]
  exact ((h 0).smul_measure (by simp)).add_measure ((h 1).smul_measure (by simp))
have agree : f =ᶠ[MeasureTheory.ae μ] g := by
  refine MeasureTheory.ae_add_measure_iff.mpr ⟨MeasureTheory.ae_smul_measure ?_ _,MeasureTheory.ae_smul_measure ?_ _⟩
  all_goals simp [MeasureTheory.ae_dirac_eq,f,g]
have hist : ∀ t : ℝ, 0≤t → WholeReference.history a t = MeasurableSpace.comap f inferInstance := by
  intro t ht
  apply le_antisymm
  · exact iSup_le fun _ => le_rfl
  · exact le_iSup (fun s : {s : ℝ // 0 ≤ s ∧ s ≤ t} => MeasurableSpace.comap (a.market s.val) inferInstance) ⟨0,le_rfl,ht⟩
refine ⟨prob,by norm_num [a],by norm_num [a],by norm_num [a],by norm_num [a],?_,?_,integrable g,?_,?_,?_,?_⟩
· intro w
  exact Nat.cast_nonneg _
· exact fun _ _ => trivial
· rw [hist _ (by norm_num [a])]
  intro h
  have ex := h (show MeasurableSet (Set.Ici (2:ℝ)) from measurableSet_Ici)
  obtain ⟨b,hb,he⟩ := ex
  have equiv := Set.ext_iff.mp he
  have hh := (equiv (2:Fin 3)).mpr (show g 2 ∈ Set.Ici (2:ℝ) by norm_num [g])
  have hn := (equiv (0:Fin 3)).mp (show f 0 ∈ b from hh)
  change g 0 ∈ Set.Ici (2:ℝ) at hn
  norm_num [g] at hn
· intro t ht _
  rw [hist t ht]
  refine ⟨Measurable.of_comap_le le_rfl,integrable f,?_,?_,fun _ _ => trivial,integrable f⟩
  · intro w
    change 0 ≤ f w
    simp only [f]
    split <;> norm_num
  · intro S _
    exact MeasureTheory.integral_congr_ae (MeasureTheory.ae_restrict_of_ae agree)
· exact fun _ _ _ _ _ => ⟨le_rfl,fun _ _ => rfl⟩
· intro indep
  let S := f ⁻¹' Set.Ici (1:ℝ)
  have hs : @MeasurableSet _ (WholeReference.history a a.finish) S := by
    rw [hist _ (by norm_num [a])]
    exact ⟨Set.Ici (1:ℝ),measurableSet_Ici,rfl⟩
  have he := indep S hs (Set.Ici 1) measurableSet_Ici
  change μ (S ∩ g ⁻¹' Set.Ici (1:ℝ)) = μ S * μ (g ⁻¹' Set.Ici (1:ℝ)) at he
  have hh := congrArg ENNReal.toReal he
  norm_num [μ,S,f,g,MeasureTheory.Measure.add_apply,MeasureTheory.Measure.smul_apply,MeasureTheory.Measure.dirac_apply,Set.indicator,ENNReal.toReal_mul,ENNReal.toReal_inv] at hh
""",
    ),
    # A two-atom moment witness and a strict inequality on the entire wholesale range.
    "P0456": (
        "()",
        "⟨2,1,4,2,2,1/2⟩",
        """
have hs : ProfitSharing.sigma a = 1 := by
  norm_num [ProfitSharing.sigma,a]
have hr : Real.sqrt 4 = 2 := by
  rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤2)]
have ht : ProfitSharing.threshold a = 1 := by
  unfold ProfitSharing.threshold
  rw [hs]
  norm_num [a,hr]
have ha : ∀ w, ProfitSharing.alpha a w=1-w := by
  intro w
  norm_num [ProfitSharing.alpha,a]
have hg : ∀ w, ProfitSharing.wholesaleRange a w → 0 < ProfitSharing.gap a (ProfitSharing.alpha a w) ∧
    1/2 < Real.sqrt (ProfitSharing.gap a (ProfitSharing.alpha a w)) := by
  intro w hw
  obtain ⟨lo,hi⟩ := hw
  change 1/2 ≤ w at lo
  rw [ht] at hi
  have bound : 1/4 < ProfitSharing.gap a (ProfitSharing.alpha a w) := by
    rw [ha]
    norm_num [ProfitSharing.gap,ProfitSharing.beta,a]
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr lo)]
  have pos := lt_trans (by norm_num : (0:ℝ)<1/4) bound
  exact ⟨pos,by nlinarith [Real.sq_sqrt pos.le,Real.sqrt_nonneg (ProfitSharing.gap a (ProfitSharing.alpha a w))]⟩
refine ⟨?_,by norm_num [a],by norm_num [a],by rw [hs]; norm_num,by rw [ht]; norm_num [a],?_,1,⟨⟨by norm_num [a],ht.ge⟩,?_⟩,by norm_num [a]⟩
· refine ⟨2,fun _ => 1/2,fun _ => 2,fun i => if i.val=0 then 0 else 2,?_⟩
  norm_num [a,Fin.forall_fin_succ,Fin.sum_univ_two,Fin.val_succ]
· intro w hw
  refine ⟨(hg w hw).1,?_⟩
  unfold ProfitSharing.capacity
  rw [hs]
  have h : 0 ≤ ProfitSharing.alpha a w := by
    rw [ha]
    exact sub_nonneg.mpr (hw.2.trans ht.le)
  exact add_pos_of_pos_of_nonneg (show 0 < (1:ℝ) by norm_num)
    (mul_nonneg (div_nonneg h (Real.sqrt_nonneg _)) zero_le_one)
· intro z hz ne
  have le := hz.2.trans ht.le
  have low := (hg z hz).2
  have h := lt_of_le_of_ne le ne
  let r := Real.sqrt (ProfitSharing.gap a (ProfitSharing.alpha a z))
  have rpos : 0 < r := lt_trans (by norm_num : (0:ℝ)<1/2) low
  have h1 : ProfitSharing.wholesaleProfit a 1 = 1/2 := by
    unfold ProfitSharing.wholesaleProfit ProfitSharing.capacity
    rw [ha]
    norm_num [a]
  rw [h1]
  unfold ProfitSharing.wholesaleProfit ProfitSharing.capacity
  rw [hs,mul_one]
  change (z-1/2)*(1+ProfitSharing.alpha a z/r)<1/2
  conv_lhs => rhs; rhs; lhs; rw [ha]
  rw [mul_add,mul_one,←mul_div_assoc,←lt_sub_iff_add_lt',div_lt_iff rpos]
  change 1/2 < r at low
  nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr low)]
""",
    ),
    # Uniform law, including an a.e. proof of the increasing hazard property.
    "P0440": (
        "()",
        "⟨StieltjesFunction.id.measure.restrict (Set.Ioc 0 1),(Set.Ioc (0:ℝ) 1).indicator (fun _ => 1),1,1/2,0,1⟩",
        """
let μ := StieltjesFunction.id.measure
let ν := μ.restrict (Set.Ioc 0 1)
have h : MeasureTheory.IsProbabilityMeasure ν := by
  constructor
  simp [ν,μ,MeasureTheory.Measure.restrict_apply_univ,StieltjesFunction.measure_Ioc]
have tail : ∀ z : ℝ, 0 ≤ z → (ν (Set.Ioi z)).toReal = max (1-z) 0 := by
  intro z hz
  rw [MeasureTheory.Measure.restrict_apply measurableSet_Ioi,Set.inter_comm,Set.Ioc_inter_Ioi,StieltjesFunction.measure_Ioc,ENNReal.toReal_ofReal']
  simp [sup_eq_max,max_eq_right hz]
have pos : ∀ z : ℝ, 0 ≤ z → 0 < (ν (Set.Ioi z)).toReal → z < 1 := by
  intro z hz ht
  rw [tail z hz] at ht
  exact sub_pos.mp ((lt_max_iff.mp ht).resolve_right (lt_irrefl _))
refine ⟨⟨by norm_num [a],by norm_num [a,Set.mem_Icc],by norm_num [a,Set.mem_Icc],h,?_,?_,?_,?_,?_,?_⟩,by norm_num [a],by norm_num [a],1,zero_lt_one,?_⟩
· exact (MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun x hx => hx.1.le
· exact measurable_const.indicator measurableSet_Ioc
· apply Filter.eventually_of_forall
  intro x
  simp only [a,Set.indicator]
  split <;> norm_num
· rw [MeasureTheory.integrable_indicator_iff measurableSet_Ioc,MeasureTheory.integrableOn_const]
  right
  rw [StieltjesFunction.measure_Ioc]
  exact ENNReal.ofReal_lt_top
· intro x
  simp only [a,MeasureTheory.Measure.restrict_apply measurableSet_Iic,MeasureTheory.setIntegral_indicator measurableSet_Ioc,MeasureTheory.setIntegral_const,smul_eq_mul,mul_one]
· refine ⟨fun z => 1/(1-z),?_,?_⟩
  · intro u hu v hv huv
    have ht := pos v hv.1 hv.2
    exact one_div_le_one_div_of_le (sub_pos.mpr ht) (sub_le_sub_left huv 1)
  · have nz : ∀ᵐ x ∂μ, x ≠ (0:ℝ) := by
      rw [MeasureTheory.ae_iff]
      simp [μ,MeasureTheory.measure_singleton]
    apply nz.mono
    intro z hn hz ht
    have hl := pos z hz ht
    change (1 / (1-z))*(ν (Set.Ioi z)).toReal = (Set.Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) z
    rw [tail z hz,max_eq_left (sub_nonneg.mpr hl.le),div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hl)),Set.indicator_of_mem (show z ∈ Set.Ioc (0:ℝ) 1 from ⟨lt_of_le_of_ne hz (Ne.symm hn),hl.le⟩)]
· intro z
  simp [a,MeasureTheory.Measure.restrict_apply measurableSet_Iic,Set.inter_comm (Set.Iic z),Set.Ioc_inter_Iic,StieltjesFunction.measure_Ioc,ENNReal.toReal_ofReal',inf_eq_min,max_comm]
""",
    ),
    "P0441": (
        "()",
        "⟨1,1,2,2,fun _ => StieltjesFunction.id.measure.restrict (Set.Ioc 0 1)⟩",
        """
let μ := StieltjesFunction.id.measure.restrict (Set.Ioc 0 1)
have h : MeasureTheory.IsProbabilityMeasure μ := by
  constructor
  simp [μ,MeasureTheory.Measure.restrict_apply_univ,StieltjesFunction.measure_Ioc]
refine ⟨⟨by norm_num [a],le_rfl,?_⟩,by norm_num [a],by norm_num [a],3,1,by norm_num,by norm_num [a],?_⟩
· intro p hp
  refine ⟨h,1,zero_le_one,?_⟩
  exact (MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun x hx => ⟨hx.1.le,hx.2⟩
· intro p hp z
  have he : p=2 := le_antisymm hp.2 hp.1
  subst p
  simp [a,MeasureTheory.Measure.restrict_apply measurableSet_Iic,Set.inter_comm (Set.Iic z),Set.Ioc_inter_Iic,StieltjesFunction.measure_Ioc,ENNReal.toReal_ofReal',inf_eq_min,max_comm]
  <;> norm_num
""",
    ),
    "P0444": (
        "⟨2,1,1,1,2⟩",
        "⟨fun _ _ => 2,fun _ _ _ => 0,fun _ v => if v = (fun _ _ _ => 2) then 1 else 0, fun _ _ _ _ => 1, fun _ _ _ _ _ => 3⟩",
        """
let v₀ : FleetArrivalScopes.Demand m := fun _ _ _ => 2
refine ⟨⟨by decide,by decide,fun _ _ => ⟨by change 0 < (2:Nat); decide,le_rfl⟩,⟨0,0,rfl⟩,fun _ _ _ _ => rfl,?_⟩,by decide,by decide,by decide,?_,?_⟩
· intro t _
  refine ⟨?_,(hasSum_ite_eq v₀ (1:ℝ)).summable,tsum_ite_eq v₀ (1:ℝ)⟩
  intro v
  simp only [a]
  split <;> norm_num
· intro j k n _
  exact ⟨0,n.isLt⟩
· intro t _
  have uniq : ∀ v, 0 < a.mass t v → v=v₀ := by
    intro v hv
    by_contra h
    change 0 < (if v = v₀ then (1:ℝ) else 0) at hv
    simp [h] at hv
  refine ⟨(Set.finite_singleton v₀).subset (fun v hv => uniq v hv),?_⟩
  intro v hv
  refine ⟨1,1,by decide,by decide,?_⟩
  rw [uniq v hv]
  simp [a,v₀]
""",
    ),
    "P0446": (
        "⟨1,1,1,1⟩",
        "⟨MeasureTheory.Measure.dirac (fun _ _ => 0), fun _ _ => 1,fun _ => 2⟩",
        """
let w : AdaptedBookingScopes.Path m := fun _ _ => 0
have cc : ∀ (t : AdaptedBookingScopes.K m) (j : AdaptedBookingScopes.J m) (z : ℝ), 0 ≤ z →
    (a.law {y | y t j ≤ z}).toReal = 1 := by
  intro t j z hz
  change ((MeasureTheory.Measure.dirac w) _).toReal = 1
  rw [MeasureTheory.Measure.dirac_apply_of_mem (show w ∈ {y : AdaptedBookingScopes.Path m | y t j ≤ z} from hz)]
  simp
refine ⟨⟨⟨le_rfl,by dsimp [a]; infer_instance,fun _ => by norm_num [a],fun _ => ⟨1,fun _ => Or.inr rfl⟩,?_,?_⟩,⟨by decide,fun _ => ⟨2,by simp [a]⟩,?_⟩,trivial⟩,by decide,by decide⟩
· intro t
  constructor
  · simp [a,MeasureTheory.ae_dirac_eq]
  · intro j
    constructor
    · apply (MeasureTheory.integrable_const (μ:=a.law) (0:ℝ)).congr
      simp [a,MeasureTheory.ae_dirac_eq,Filter.EventuallyEq]
    · apply (continuousOn_const (c:=(1:ℝ))).congr
      exact fun z h => cc t j z (le_of_lt h)
· intro h _
  simp [m,AdaptedBookingScopes.K,Fin.prod_univ_one,Fin.forall_fin_succ]
· intro t j
  refine ⟨1,zero_lt_one,?_⟩
  intro z hz
  change (a.law {y | y t j ≤ z}).toReal = (a.law {y | y t j ≤ 0}).toReal + (1-(a.law {y | y t j ≤ 0}).toReal)*min 1 (z/1)
  rw [cc t j z hz,cc t j 0 le_rfl]
  norm_num
""",
    ),
    "P0487": (
        "⟨1⟩",
        "⟨2,1,1,some 3,MeasureTheory.Measure.dirac 3,MeasureTheory.Measure.dirac (fun _ => 3),fun n _ _ => n⟩",
        """
refine ⟨⟨⟨by decide,?_,by dsimp [a]; infer_instance,by dsimp [a]; infer_instance,?_,?_⟩,trivial⟩,by decide,by norm_num [a]⟩
· simp [a]
  <;> norm_num
· intro z _ hz
  have h := hz 3 rfl
  simp [a,MeasureTheory.Measure.dirac_apply_of_mem (show (3:ℝ) ∈ Set.Ici z from le_of_lt h)]
· intro h _
  simp [a,m,DebtPricingScopes.T,Fin.prod_univ_one,Fin.forall_fin_succ,MeasureTheory.Measure.dirac_apply,Set.indicator]
""",
    ),
    # Three periods, lead time one, and nonconstant two-point demand.
    "P0490": (
        "⟨3,1⟩",
        "⟨1,2,((1:ENNReal)/2) • MeasureTheory.Measure.dirac 0 + ((1:ENNReal)/2) • MeasureTheory.Measure.dirac 2, (0,fun _ => 0)⟩",
        """
refine ⟨⟨by decide,by decide,by norm_num [a],by norm_num [a],?_,?_,?_,?_,trivial⟩,rfl,2,by norm_num,?_,?_⟩
· constructor
  simpa [a,MeasureTheory.Measure.add_apply,MeasureTheory.Measure.smul_apply] using ENNReal.add_halves (1:ENNReal)
· refine MeasureTheory.ae_add_measure_iff.mpr ⟨MeasureTheory.ae_smul_measure ?_ _,MeasureTheory.ae_smul_measure ?_ _⟩
  all_goals simp [MeasureTheory.ae_dirac_eq] <;> norm_num
· have h : ∀ v : ℝ, MeasureTheory.Integrable (fun z : ℝ => z^3) (MeasureTheory.Measure.dirac v) := by
    intro v
    apply (MeasureTheory.integrable_const (μ:=MeasureTheory.Measure.dirac v) (v^3)).congr
    simp [MeasureTheory.ae_dirac_eq,Filter.EventuallyEq]
  exact ((h 0).smul_measure (by simp)).add_measure ((h 2).smul_measure (by simp))
· intro z
  have h : (1:ENNReal)/2 < 1 := ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top
  by_cases h0 : z=0
  · subst z
    norm_num [a,MeasureTheory.Measure.add_apply,MeasureTheory.Measure.smul_apply,MeasureTheory.Measure.dirac_apply,Set.indicator,h.ne]
  by_cases h2 : z=2
  · subst z
    norm_num [a,MeasureTheory.Measure.add_apply,MeasureTheory.Measure.smul_apply,MeasureTheory.Measure.dirac_apply,Set.indicator,h.ne]
  simp [a,MeasureTheory.Measure.add_apply,MeasureTheory.Measure.smul_apply,MeasureTheory.Measure.dirac_apply,Set.indicator,Ne.symm h0,Ne.symm h2]
all_goals norm_num [a,MeasureTheory.Measure.add_apply,MeasureTheory.Measure.smul_apply,MeasureTheory.Measure.dirac_apply,Set.indicator]
""",
    ),
}
