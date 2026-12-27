open BrownianQueue Limit Sections MeasureTheory Set Filter MeasurableSpace
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1800000
namespace TimeSections40
variable {p : Parameter} {d : Input p}

theorem vectorBound (x : V p) : ∃ n : ℕ, ∀ i, x i ≤ n := by
  obtain ⟨b,hb⟩ := (Set.finite_range x).bddAbove
  obtain ⟨n,hn⟩ := exists_nat_gt b
  exact ⟨n,fun i => (hb (Set.mem_range_self i)).trans hn.le⟩

theorem boxMeasurable (a : V p) : MeasurableSet (Iic a) := by
  have e : Iic a = ⋂ i, {x : V p | x i ≤ a i} := by
    ext x; simp only [mem_Iic,mem_iInter,mem_setOf_eq];rfl
  rw [e]
  exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply i) measurable_const

theorem boxSigma (p : Parameter) :
    (inferInstance : MeasurableSpace (V p)) = generateFrom (range Iic) := by
  apply le_antisymm _ (generateFrom_le (by rintro _ ⟨a,rfl⟩; exact boxMeasurable a))
  letI m : MeasurableSpace (V p) := generateFrom (range Iic)
  suffices h : @Measurable (V p) (V p) m MeasurableSpace.pi id from fun s hs => h hs
  apply measurable_pi_lambda
  intro i
  apply measurable_of_Iic
  intro r
  let a := fun (n : Nat) (j : I p) => if j=i then r else (n:ℝ)
  have e : (fun x : V p => id x i) ⁻¹' Iic r = ⋃ n, Iic (a n) := by
    ext x
    simp only [mem_preimage,mem_Iic,mem_iUnion,id_eq]
    constructor
    · intro h
      obtain ⟨n,hn⟩ := vectorBound x
      refine ⟨n,fun j => ?_⟩
      by_cases e : j=i
      · simpa [a,e] using h
      · simpa [a,e] using hn j
    · rintro ⟨n,hn⟩;simpa [a] using hn i
  rw [e]
  exact MeasurableSet.iUnion fun n => measurableSet_generateFrom (Set.mem_range_self (a n))

def past (d : Input p) (u : Process p) (t : ℝ) (B : Set (Set p.Outcome)) :=
  (B (fun _ => True) ∧ (∀ A, B A → B (fun w => ¬A w)) ∧
    (∀ F : ℕ → Set p.Outcome, (∀ i, B (F i)) → B (fun w => ∃ i,F i w)) ∧
    ∀ A : Set p.Outcome, d.law {w | A w}=0 → B A) ∧
    ∀ (r : ℝ) i (c : ℝ), (0 ≤ r ∧ r ≤ t) →
      B (fun w => d.noise r.toNNReal w i ≤ c) ∧ B (fun w => u r.toNNReal w i ≤ c)

def event (d : Input p) (u : Process p) (t : ℝ) (A : Set p.Outcome) :=
  ∀ B, past d u t B → B (fun w => A w)
theorem filtration (d : Input p) (u : Process p) (t : ℝ) (ht : 0 ≤ t) (A : Set p.Outcome) :
    event d u t A ↔ @MeasurableSet _ (history d u t.toNNReal) A := by
  let m := history d u t.toNNReal
  constructor
  · intro h
    apply h (@MeasurableSet _ m)
    refine ⟨⟨@MeasurableSet.univ _ m, fun _ he => he.compl,?_,?_⟩,?_⟩
    · intro F hf
      have e : (fun w => ∃ i, F i w) = ⋃ i,F i := Set.ext fun _ => Set.mem_iUnion.symm
      rw [e]
      exact MeasurableSet.iUnion hf
    · intro e he
      exact (show generateFrom {s | d.law s = 0} ≤ m from le_sup_left) e
        (measurableSet_generateFrom he)
    intro r i c hrc
    have hr : r.toNNReal ≤ t.toNNReal := Real.toNNReal_le_toNNReal hrc.2
    have hj : MeasurableSpace.comap (u r.toNNReal) MeasurableSpace.pi ⊔
        MeasurableSpace.comap (d.noise r.toNNReal) MeasurableSpace.pi ≤ m :=
      le_sup_of_le_right (le_iSup_of_le r.toNNReal (le_iSup_of_le hr le_rfl))
    have au : @Measurable _ _ m MeasurableSpace.pi (u r.toNNReal) :=
      Measurable.of_comap_le (le_trans le_sup_left hj)
    have an : @Measurable _ _ m MeasurableSpace.pi (d.noise r.toNNReal) :=
      Measurable.of_comap_le (le_trans le_sup_right hj)
    exact ⟨(measurable_pi_iff.mp an i) measurableSet_Iic,
      (measurable_pi_iff.mp au i) measurableSet_Iic⟩
  · intro h B hb
    let mB : MeasurableSpace p.Outcome :=
      ⟨B,by rw [← compl_univ]; exact hb.1.2.1 _ hb.1.1,
        hb.1.2.1,fun F hf => by
          have e : (⋃ i, F i) = (fun w => ∃ i, F i w) := Set.ext fun _ => Set.mem_iUnion
          rw [e]; exact hb.1.2.2.1 F hf⟩
    have le : m ≤ mB := by
      refine sup_le (generateFrom_le fun A hA => hb.1.2.2.2 A hA) ?_
      apply iSup_le; intro r;apply iSup_le; intro hr
      have rt : (r:ℝ) ≤ t := (Real.coe_toNNReal _ ht) ▸ (show (r:ℝ) ≤ (t.toNNReal:ℝ) from hr)
      have b (i : I p) (c : ℝ) := hb.2 r i c ⟨r.2,rt⟩
      simp only [Real.toNNReal_coe] at b
      apply sup_le
      · apply Measurable.comap_le
        exact measurable_pi_lambda _ (fun i => measurable_of_Iic (fun c => (b i c).2))
      · apply Measurable.comap_le
        exact measurable_pi_lambda _ (fun i => measurable_of_Iic (fun c => (b i c).1))
    exact le A h

def cond (d : Input p) (u : Process p) :=
  ∀ (s t : ℝ) (A : Set p.Outcome) (c : V p), (0 ≤ s ∧ s ≤ t) ∧ event d u s A →
    (d.law {w | A w ∧ ∀ i, d.noise t.toNNReal w i - d.noise s.toNNReal w i ≤ c i}).toReal =
    (d.law {w | A w}).toReal *
    (d.law {w | ∀ i, d.noise t.toNNReal w i - d.noise s.toNNReal w i ≤ c i}).toReal

theorem independence (hd : (gold p).accepts d) (u : Process p) : cond d u ↔ independent d u := by
  constructor
  · intro h s t hst A hA v hv
    have br := hd.2.2.2.2.2
    letI : IsProbabilityMeasure d.law := ⟨br.1⟩
    let f : p.Outcome → V p := fun w i => d.noise t w i - d.noise s w i
    have mf : Measurable f := (br.2.2.1 t).sub (br.2.2.1 s)
    let μ := (d.law.restrict A).map f
    let ν := d.law A • d.law.map f
    have eq : μ = ν := by
      apply Measure.ext_of_generateFrom_of_iUnion (range Iic)
        (fun n : ℕ => Iic (fun _ : I p => (n:ℝ))) (boxSigma p)
      · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ _
        exact ⟨a ⊓ b,Iic_inter_Iic.symm⟩
      · exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr (vectorBound x)
      · exact fun n => Set.mem_range_self _
      · exact fun _ => measure_ne_top μ _
      rintro _ ⟨a,rfl⟩
      have he : event d u s A := (filtration d u s s.2 A).mpr (by simpa only [Real.toNNReal_coe] using hA)
      have g := h s t A a ⟨⟨s.2,hst⟩,he⟩
      rw [Real.toNNReal_coe,Real.toNNReal_coe,← ENNReal.toReal_mul] at g
      dsimp only [μ,ν]
      rw [Measure.map_apply mf (boxMeasurable _),Measure.restrict_apply (mf (boxMeasurable _)),
        Set.inter_comm,Measure.smul_apply,Measure.map_apply mf (boxMeasurable _)]
      exact (ENNReal.toReal_eq_toReal (measure_ne_top _ _)
        (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mp g
    have he := congrArg (fun m : Measure (V p) => m v) eq
    dsimp only [μ,ν] at he
    rw [Measure.map_apply mf hv,Measure.restrict_apply (mf hv),
      Set.inter_comm,Measure.smul_apply,Measure.map_apply mf hv] at he
    exact he
  · rintro h s t A a ⟨⟨hs,hst⟩,he⟩
    have e := h s.toNNReal t.toNNReal (Real.toNNReal_le_toNNReal hst) A
      ((filtration d u s hs A).mp he) (Iic a) (boxMeasurable a)
    rw [← ENNReal.toReal_mul]
    exact congrArg ENNReal.toReal e

def b (d : Input p) (a : Decision p) (w : p.Outcome) (i : I p) (r : ℝ) :=
  let x := a.x r.toNNReal w
  let u := a.u r.toNNReal w
  let v := max (∑ j, x j) 0 * u i
  avg d d.hatArr i - load d i * avg d d.hatSrv i -
    avg d d.srv i * (x i - v) - avg d d.abd i * v
def c (d : Input p) (a : Decision p) (w : p.Outcome) (r : ℝ) :=
  let x := a.x r.toNNReal w
  let u := a.u r.toNNReal w
  let v := fun i => max (∑ j, x j) 0 * u i
  d.charge * Real.rpow (∑ i, v i * v i) (d.power/2)
theorem bEq (d : Input p) (a : Decision p) : b d a = rate d a := by
  funext w i r;dsimp only [b,rate,drift,queue];rw [max_comm]
theorem cEq (d : Input p) (a : Decision p) : c d a = running d a := by
  funext w r;dsimp only [c,running,queue]
  rw [max_comm,Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity),show 1/(2:ℝ)*d.power=d.power/2 by ring]
  simp only [pow_two]
  rfl
def cut (T : ℝ) (f : ℝ → ℝ) (r : ℝ) := if 0 ≤ r ∧ r ≤ T then f r else 0
theorem cutInd (T : ℝ) (f : ℝ → ℝ) : cut T f = (Icc 0 T).indicator f := by
  funext r; simp [cut,indicator,mem_Icc]
theorem cutInt (T : ℝ) (f : ℝ → ℝ) :
    (∫ r, cut T f r) = ∫ r in Icc 0 T, f r := by rw [cutInd,integral_indicator measurableSet_Icc]
theorem cutIff (T : ℝ) (f : ℝ → ℝ) :
    Integrable (cut T f) ↔ IntegrableOn f (Icc 0 T) := by
  rw [cutInd, integrable_indicator_iff measurableSet_Icc]
def actions (u : Process p) :=
  ∀ t : ℝ, (∀ i, Measurable (fun w => u t.toNNReal w i) ∧ (∀ w, 0 ≤ u t.toNNReal w i)) ∧
    (∀ w, (∑ i, u t.toNNReal w i)=1)
def state (d : Input p) (a : Decision p) :=
  (∀ (t : ℝ) i (r : ℝ), 0 ≤ t → event d a.u t (fun w => a.x t.toNNReal w i ≤ r)) ∧
  d.law {w | ¬(∀ i, Continuous (fun t : ℝ => a.x t.toNNReal w i) ∧
    a.x (0:ℝ).toNNReal w i = d.initial i ∧
    (∀ t : ℝ, 0 ≤ t → a.x t.toNNReal w i =
      d.initial i + (∫ z, cut t (b d a w i) z) + d.noise t.toNNReal w i))} = 0
def finiteCost (d : Input p) (a : Decision p) :=
  ∀ t : ℝ, 0 < t →
    Measurable (fun w => ∫ r, cut t (c d a w) r) ∧
    d.law {w | ¬((∀ i, Integrable (cut t (b d a w i))) ∧ Integrable (cut t (c d a w)))} = 0
theorem submittedFeasible (u x : Process p) :
    (submitted p).feasible d (u,x) ↔ actions u ∧ cond d u ∧ state d ⟨u,x⟩ ∧ finiteCost d ⟨u,x⟩ := by
  rfl

theorem actionIff (u : Process p) :
    actions u ↔ process u ∧ (∀ t w, shares (u t w)) := by
  constructor
  · intro h
    have g (t : ℝ≥0) := h t
    simp only [Real.toNNReal_coe] at g
    exact ⟨fun t => measurable_pi_lambda _ fun i => ((g t).1 i).1,
      fun t w => ⟨fun i => ((g t).1 i).2 w,(g t).2 w⟩⟩
  · rintro ⟨meas,s⟩ t
    exact ⟨fun i => ⟨measurable_pi_iff.mp (meas _) i,fun w => (s _ w).1 i⟩,fun w => (s _ w).2⟩

theorem stateIff (d : Input p) (a : Decision p) :
    state d a ↔ (∀ t, @Measurable _ _ (history d a.u t) _ (a.x t)) ∧
      ∀ᵐ w ∂d.law, Continuous (fun t => a.x t w) ∧ a.x 0 w = d.initial ∧
        ∀ (t : ℝ≥0) i, a.x t w i = d.initial i + (∫ r in Icc 0 (t:ℝ), rate d a w i r) + d.noise t w i := by
  unfold state
  rw [bEq]
  simp only [cutInt,Real.toNNReal_zero]
  constructor
  · rintro ⟨m,h⟩
    constructor
    · intro t
      letI : MeasurableSpace p.Outcome := history d a.u t
      apply measurable_pi_lambda
      intro i
      apply measurable_of_Iic
      intro c
      simpa only [Real.toNNReal_coe] using (filtration d a.u t t.2 _).mp (m t i c t.2)
    · apply Filter.Eventually.mono (show ∀ᵐ w ∂d.law, _ from h)
      intro w hw
      refine ⟨continuous_pi fun i => ?_,funext fun i => (hw i).2.1,fun t i => ?_⟩
      · have c := (hw i).1.comp (show Continuous (fun t : ℝ≥0 => (t:ℝ)) from continuous_subtype_val)
        simpa only [Function.comp_def,Real.toNNReal_coe] using c
      · simpa only [Real.toNNReal_coe] using (hw i).2.2 t t.2
  · rintro ⟨m,h⟩
    constructor
    · intro t i r ht
      letI : MeasurableSpace p.Outcome := history d a.u t.toNNReal
      exact (filtration d a.u t ht _).mpr ((measurable_pi_iff.mp (m _) i) measurableSet_Iic)
    · apply Filter.Eventually.mono h
      intro w hw i
      refine ⟨(continuous_pi_iff.mp hw.1 i).comp continuous_real_toNNReal,
        congrFun hw.2.1 i, fun t ht => ?_⟩
      simpa only [Real.coe_toNNReal _ ht] using hw.2.2 t.toNNReal i

theorem costIff (d : Input p) (a : Decision p) :
    finiteCost d a ↔ ∀ t : ℝ, 0 < t →
      Measurable (total d a t) ∧
      ∀ᵐ w ∂d.law, (∀ i, IntegrableOn (rate d a w i) (Icc 0 t)) ∧
         IntegrableOn (running d a w) (Icc 0 t) := by
  unfold finiteCost total
  simp only [bEq,cEq,cutInt,cutIff]
  rfl

theorem actualFeasible (hd : (gold p).accepts d) (a : Decision p) :
    (submitted p).feasible d (a.u,a.x) ↔ dynamicsOf d a := by
  rw [submittedFeasible, actionIff, independence hd, stateIff, costIff]
  constructor
  · rintro ⟨⟨u,s⟩,j,⟨m,h⟩,cst⟩
    refine ⟨m,u,s,j,?_,?_⟩
    · have k : ∀ᵐ w ∂d.law, ∀ n : ℕ, ∀ i,
          IntegrableOn (rate d a w i) (Icc 0 ((n:ℝ)+1)) := by
        apply ae_all_iff.mpr
        intro n
        filter_upwards [(cst ((n:ℝ)+1) (by positivity)).2] with w hw
        exact hw.1
      filter_upwards [k,h] with w hw hr
      refine ⟨hr.1,fun t i => ⟨?_,hr.2.2 t i⟩⟩
      obtain ⟨n,hn⟩ := exists_nat_gt (t:ℝ)
      exact (hw n i).mono_set (Icc_subset_Icc_right (by linarith))
    · intro T hT
      refine ⟨?_,(cst T hT).1⟩
      filter_upwards [(cst T hT).2] with w hw
      exact hw.2.aestronglyMeasurable
  · intro h
    obtain ⟨u,s,j,m,e,_,k⟩ := (strong hd a).mp h
    refine ⟨⟨u,s⟩,j,⟨m,?_⟩,?_⟩
    · filter_upwards [e] with w hw
      exact ⟨hw.1.1,hw.2,fun t i => (hw.1.2 t i).2⟩
    · intro T hT
      refine ⟨(k T hT).2,?_⟩
      filter_upwards [e,(k T hT).1] with w hw hg
      refine ⟨fun i => ?_,hg⟩
      simpa only [Real.coe_toNNReal _ hT.le] using (hw.1.2 T.toNNReal i).1

def price (d : Input p) (a : Decision p) (T : ℝ) : ℝ≥0∞ :=
  ∫⁻ w, ENNReal.ofReal ((∫ r, cut T (c d a w) r) / T) ∂d.law
theorem actualScore (hd : (gold p).accepts d) (a : Decision p) (h : dynamicsOf d a) :
    (submitted p).value d (a.u,a.x) = performance d a := by
  change sInf (range fun r : ℝ => sSup (range fun T : ℝ => if max r 0 < T then price d a T else 0)) = _
  rw [← sameCost hd a h]
  have e (T : ℝ) (ht : 0 < T) :
      price d a T = (∫⁻ w, ENNReal.ofReal (total d a T w) ∂d.law) / ENNReal.ofReal T := by
    unfold price total
    simp only [cEq,cutInt,ENNReal.ofReal_div_of_pos ht]
    simp only [div_eq_mul_inv]
    exact lintegral_mul_const _ (ENNReal.measurable_ofReal.comp (h.2.2.2.2.2 T ht).2)
  unfold goal
  rw [atTop_basis_Ioi.limsup_eq_iInf_iSup]
  change (⨅ r : ℝ, ⨆ T : ℝ, if max r 0 < T then price d a T else 0) = _
  simp only [iInf_true,mem_Ioi]
  apply le_antisymm
  · apply le_iInf; intro r
    refine iInf_le_of_le r ?_
    apply iSup_le;intro T
    split
    · next ht =>
      rw [e T (lt_of_le_of_lt (le_max_right _ _) ht)]
      exact le_iSup_of_le T (le_iSup_of_le (lt_of_le_of_lt (le_max_left _ _) ht) le_rfl)
    · exact bot_le
  · apply le_iInf;intro r
    refine iInf_le_of_le (max r 0) ?_
    apply iSup_le;intro T;apply iSup_le; intro ht
    refine le_iSup_of_le T ?_
    rw [if_pos ht, e T (lt_of_le_of_lt (le_max_right _ _) ht)]

theorem equivalent (p : Parameter) : PlanGraph.Equivalent (Sections.paper p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd a ha
    exact ⟨(a.u,a.x),(actualFeasible hd a).mpr ha,rfl,actualScore hd a ha⟩
  · rintro d hd ⟨u,x⟩ h
    let a : Decision p := ⟨u,x⟩
    have k := (actualFeasible hd a).mp h
    exact ⟨a,k,rfl,(actualScore hd a k).symm⟩
end TimeSections40
end
#print axioms TimeSections40.equivalent
#check TimeSections40.equivalent
