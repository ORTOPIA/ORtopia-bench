import Proof
import Mathlib.MeasureTheory.MeasurableSpace.Card
import Mathlib.Data.Real.Cardinality
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
-- counter 紧群正规 Haar 构造完整可数独立过程，证明存在全合法输入。负时间任意外推导致参考全域可测性失败，与经营期内阈值无关。
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
namespace StoppedPrices
open MeasureTheory Set Filter WholeReference
open scoped ENNReal BigOperators Topology NNReal Cardinal


theorem notBorel : ∃ s : Set ℝ≥0, ¬MeasurableSet s := by
  by_contra! h
  obtain ⟨s,hs,gen⟩ := MeasurableSpace.CountablyGenerated.isCountablyGenerated (α:=ℝ≥0)
  have le : Cardinal.mk s ≤ 𝔠 := by
    exact (Cardinal.mk_le_aleph0_iff.mpr hs.to_subtype).trans Cardinal.aleph0_le_continuum
  have a := MeasurableSpace.cardinal_measurableSet_le_continuum le
  have b : Cardinal.mk ℝ≥0 = 𝔠 := by
    exact Cardinal.mk_Ici_real 0
  have e : @MeasurableSet ℝ≥0 (MeasurableSpace.generateFrom s) = @MeasurableSet ℝ≥0 inferInstance :=
    congrArg (fun σ => @MeasurableSet ℝ≥0 σ) gen.symm
  rw [e] at a
  have c : {t : Set ℝ≥0 | MeasurableSet t} = univ := eq_univ_of_forall h
  rw [c,Cardinal.mk_univ,Cardinal.mk_set,b] at a
  exact (Cardinal.cantor 𝔠).not_le a


variable {p : GParam}
def quote (d : Input p) (s : Set ℝ≥0) : Policy := fun t _ =>
  if 0 ≤ t then d.upper+1 else if (-t-1).toNNReal ∈ s then 1 else 0
def penalty (d : Input p) : ℝ := 0 - ∑ i, (d.salesPenalty i * max (target (d.salesTarget i)-0) 0 +
    d.cashPenalty i * max (target (d.cashTarget i)-0) 0)
def soldOut (d : Input p) (s : Set ℝ≥0) : (submitted p).Raw d :=
  ⟨quote d s,fun _ _ => [],fun _ _ => d.upper+1,fun _ => penalty d⟩

theorem rejects (d : Input p) (s : Set ℝ≥0) (ns : ¬MeasurableSet s) :
    ¬(gold p).feasible d (quote d s) := by
  intro h
  have f : Measurable (fun t : ℝ≥0 => (-(t:ℝ)-1,fun _ : Fin 0 => ((0:ℝ),(0:ℝ)))) :=
    (measurable_coe_nnreal_real.neg.sub measurable_const).prod_mk measurable_const
  have g : Measurable (fun t : ℝ≥0 => quote d s (-(t:ℝ)-1) (List.ofFn (fun _ : Fin 0 => ((0:ℝ),(0:ℝ))))) :=
    (h.2.1 0).comp f
  have q : (fun t : ℝ≥0 => quote d s (-(t:ℝ)-1) (List.ofFn (fun _ : Fin 0 => ((0:ℝ),(0:ℝ))))) ⁻¹' {1} = s := by
    ext t
    have u : ¬ 0 ≤ -(t:ℝ)-1 := by linarith [t.coe_nonneg]
    have a : -(-(t:ℝ)-1)-1 = t := by ring
    simp only [mem_preimage,mem_singleton_iff,quote,if_neg u,a,Real.toNNReal_coe]
    by_cases e : t ∈ s <;> simp [e]
  exact ns (q ▸ g (measurableSet_singleton 1))
theorem supp (d : Input p) (h : legal d) (k : Nat) :
    ∀ᵐ w ∂d.law, (w k).2 ≤ d.upper := by
  obtain ⟨_,_,r,_,law,c,_⟩ := h
  letI : IsProbabilityMeasure d.law := ⟨law.1⟩
  let b := {w : WholeReference.Path | (w k).2 ≤ d.upper}
  have hb : MeasurableSet b :=
    measurableSet_le ((measurable_pi_apply k).snd) measurable_const
  have e : d.law b = 1 := by
    refine le_antisymm (by rw [← measure_univ (μ:=d.law)];exact measure_mono (subset_univ _)) ?_
    have t : Tendsto (fun x : ℝ => Real.exp (-d.rate*x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith : -d.rate < 0))
    have u := (tendsto_const_nhds (x:=(1:ℝ))).sub t
    have v := (ENNReal.continuous_ofReal.tendsto _).comp u
    rw [sub_zero,ENNReal.ofReal_one] at v
    apply le_of_tendsto v
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    have z := law.2.1 {k} (fun _ => x) (fun _ => d.upper)
    have one := (c d.upper).2.2.2 le_rfl
    simp only [Finset.prod_singleton,one,mul_one,waitCDF,if_neg (not_lt.mpr hx)] at z
    rw [Function.comp_apply,←z]
    exact measure_mono (fun w hw => (hw k (Finset.mem_singleton_self _)).2)
  change ∀ᵐ w ∂d.law, w ∈ b
  rw [ae_iff]
  change d.law bᶜ = 0
  rw [measure_compl hb (measure_ne_top _ _),e,measure_univ,tsub_self]

theorem feasible (d : Input p) (h : legal d) (s : Set ℝ≥0) :
    (submitted p).feasible d (soldOut d s) := by
  have rate := h.2.2.2.2.1
  have cap := h.2.1
  refine ⟨?_,?_,?_⟩
  · rw [← ae_iff]
    filter_upwards [rate.2.2,ae_all_iff.mpr (supp d h)] with w hw hw'
    refine ⟨hw.1,?_,?_,?_,?_,?_⟩
    · obtain ⟨n,hn⟩ := hw.2
      refine ⟨n,?_⟩
      unfold arrival at hn
      rw [←Fin.sum_univ_eq_sum_range (fun i => (w i).1)] at hn
      exact hn
    · intro t ht
      refine ⟨?_,?_,?_⟩
      · intro z; simp [soldOut,quote,ht.1]
      · intro ht' e he
        refine ⟨1,zero_lt_one,?_⟩
        intro a h'
        simpa [soldOut,quote,h'.1.1] using he
      · intro ht' e he
        refine ⟨1,zero_lt_one,?_⟩
        intro a h'
        simpa [soldOut,quote,h'.1.1,ht.1] using he
    · intro n hn
      have no : ¬(w n).2 ≥ d.upper+1 := by linarith [hw' n]
      simp [soldOut,no]
    · intro t ht; exact ⟨fun _ => rfl,fun _ _ => rfl⟩
    · intro t u b; exact ⟨le_rfl,by simpa [soldOut] using cap,fun _ => rfl⟩
  · intro t ht
    exact ⟨measurable_const,measurable_const⟩
  · rw [← ae_iff]
    apply ae_of_all
    intro w
    simp [soldOut,penalty,Mark]
    apply Finset.sum_congr rfl
    intro i _
    cases d.salesTarget i <;> cases d.cashTarget i <;> rfl
theorem gap (p : GParam) (d : GInput p) (h : (WholeReference.model p).accepts d) :
    ∃ x : (submitted p).Raw d, (submitted p).feasible d x ∧
    ¬PlanGraph.Reachable (WholeReference.model p) d
      ((submitted p).observe d x) ((submitted p).value d x) := by
  obtain ⟨s,hs⟩ := notBorel
  refine ⟨soldOut d s, feasible d h s,?_⟩
  rintro ⟨y,hy,eq,_⟩
  change y = quote d s at eq
  exact rejects d s hs (eq ▸ hy)
end StoppedPrices
theorem domainIff : (∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) ↔
    ¬ (∃ (p : GParam) (d : GInput p), (WholeReference.model p).accepts d) := by
  constructor
  · rintro all ⟨p,d,h⟩
    obtain ⟨x,hx,n⟩ := StoppedPrices.gap p d h
    exact n (((all p).2 d h _ _).mpr ⟨x,hx,rfl,rfl⟩)
  · intro n p
    exact ⟨rfl,fun d h => (n ⟨p,d,h⟩).elim⟩
open MeasureTheory Set Filter WholeReference
open scoped ENNReal Topology BigOperators
namespace Construct
abbrev C := AddCircle (1:ℝ)
abbrev T := ℕ × Bool → C
local instance msT : MeasurableSpace T := borel T
local instance brT : BorelSpace T := ⟨rfl⟩

def full (G : Type) [TopologicalSpace G] [CompactSpace G] [Nonempty G] :
    TopologicalSpace.PositiveCompacts G :=
  ⟨⟨univ,isCompact_univ⟩,by change (interior (univ : Set G)).Nonempty; simp⟩
def base : Measure T := Measure.addHaarMeasure (full T)
instance baseInv : base.IsAddLeftInvariant := by unfold base; infer_instance
instance baseProb : IsProbabilityMeasure base := ⟨Measure.addHaarMeasure_self (K₀ := full T)⟩
theorem proj (i : ℕ × Bool) : Measurable (fun v : T => v i) :=
  (continuous_apply i).measurable
def Away (i : ℕ × Bool) (P : Set T) : Prop :=
  ∀ (v w : T), (∀ j, j ≠ i → v j = w j) → (v ∈ P ↔ w ∈ P)
theorem one (i : ℕ × Bool) (P : Set T) (E : Set C) (ha : Away i P)
    (he : MeasurableSet E) :
    base (P ∩ {v | v i ∈ E}) = base P * volume E := by
  let ν := (base.restrict P).map (fun v : T => v i)
  have ev (A : Set C) (h : MeasurableSet A) : ν A = base (P ∩ {v | v i ∈ A}) := by
    dsimp only [ν]
    rw [Measure.map_apply (proj i) h,Measure.restrict_apply ((proj i) h),inter_comm]
    rfl
  haveI inv : ν.IsAddLeftInvariant := by
    constructor
    intro c
    apply Measure.ext
    intro A hA
    have mh : Measurable (fun x : C => c + x) := measurable_const.add measurable_id
    rw [Measure.map_apply mh hA, ev _ (mh hA), ev _ hA]
    let w : T := fun j => if j=i then c else 0
    rw [← measure_preimage_add base w (P ∩ {v : T | v i ∈ A})]
    congr 1
    ext v
    change (v ∈ P ∧ c + v i ∈ A) ↔ (w+v ∈ P ∧ (w+v) i ∈ A)
    have hw : w i = c := by simp [w]
    rw [Pi.add_apply, hw, ha v (w+v) (by intro j hj; simp [w,hj])]
  have fullMass : ν (full C) = base P := by
    change ν univ = _
    rw [ev _ MeasurableSet.univ]
    simp
  have norm : (volume : Measure C) (full C) = 1 := by
    change (volume : Measure C) univ = _
    simp [C,AddCircle.measure_univ]
  have hvol := Measure.addHaarMeasure_unique (volume : Measure C) (full C)
  rw [norm,one_smul] at hvol
  have hnu := Measure.addHaarMeasure_unique ν (full C)
  rw [fullMass,← hvol] at hnu
  rw [← ev E he, hnu]
  rfl
end Construct
open MeasureTheory Set Filter WholeReference
open scoped ENNReal Topology BigOperators
namespace Construct
attribute [local instance] msT brT

def u (v : C) : ℝ := ((AddCircle.measurableEquivIoc 1 0) v).1
def wait (v : C) : ℝ := -Real.log (u v)
def cdf (b : ℝ) : ℝ := max 0 (min b 1)
theorem u_mem (v : C) : u v ∈ Ioc (0:ℝ) 1 := by
  simpa [u] using ((AddCircle.measurableEquivIoc 1 0) v).2
theorem u_mk {t : ℝ} (ht : t ∈ Ioc (0:ℝ) (0 + 1)) : u (QuotientAddGroup.mk t) = t :=
  congrArg Subtype.val ((AddCircle.measurableEquivIoc 1 0).apply_symm_apply ⟨t,ht⟩)
theorem um : Measurable u :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIoc 1 0).measurable
theorem wm : Measurable wait := um.log.neg
theorem uniform (b : ℝ) : volume {v : C | u v ≤ b} = ENNReal.ofReal (cdf b) := by
  have h : MeasurableSet {v : C | u v ≤ b} := measurableSet_le um measurable_const
  rw [← (AddCircle.measurePreserving_mk 1 0).measure_preimage h,
    Measure.restrict_apply ((AddCircle.measurePreserving_mk 1 0).measurable h)]
  have e : (QuotientAddGroup.mk ⁻¹' {v : C | u v ≤ b}) ∩ Ioc (0:ℝ) (0+1) =
      Ioc (0:ℝ) (min b 1) := by
    ext t
    change (u (QuotientAddGroup.mk t) ≤ b ∧ t ∈ Ioc (0:ℝ) (0+1)) ↔ 0 < t ∧ t ≤ min b 1
    rw [le_min_iff]
    constructor
    · rintro ⟨ht,hc⟩
      rw [u_mk hc] at ht
      exact ⟨hc.1,ht,by simpa using hc.2⟩
    · rintro ⟨h₁,h₂,h₃⟩
      have hc : t ∈ Ioc (0:ℝ) (0+1) := ⟨h₁,by simpa⟩
      exact ⟨by rwa [u_mk hc],hc⟩
  rw [e,Real.volume_Ioc,sub_zero]
  unfold cdf
  rcases le_total 0 (min b 1) with h | h
  · rw [max_eq_right h]
  · rw [max_eq_left h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
theorem expo (a : ℝ) : volume {v : C | wait v ≤ a} = ENNReal.ofReal (waitCDF 1 a) := by
  have h : MeasurableSet {v : C | wait v ≤ a} := measurableSet_le wm measurable_const
  rw [← (AddCircle.measurePreserving_mk 1 0).measure_preimage h,
    Measure.restrict_apply ((AddCircle.measurePreserving_mk 1 0).measurable h)]
  have e : (QuotientAddGroup.mk ⁻¹' {v : C | wait v ≤ a}) ∩ Ioc (0:ℝ) (0+1) =
      Icc (Real.exp (-a)) 1 := by
    ext t
    change (-Real.log (u (QuotientAddGroup.mk t)) ≤ a ∧ t ∈ Ioc (0:ℝ) (0+1)) ↔
       Real.exp (-a) ≤ t ∧ t ≤ 1
    rw [neg_le, Real.le_log_iff_exp_le (u_mem _).1]
    constructor
    · rintro ⟨ht,hc⟩
      exact ⟨by rwa [u_mk hc] at ht,by simpa using hc.2⟩
    · rintro ⟨h₁,h₂⟩
      have hc : t ∈ Ioc (0:ℝ) (0+1) := ⟨lt_of_lt_of_le (Real.exp_pos _) h₁,by simpa⟩
      exact ⟨by rwa [u_mk hc],hc⟩
  rw [e,Real.volume_Icc]
  unfold waitCDF
  rw [neg_mul,one_mul]
  split
  · rename_i ha
    rw [ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos (sub_nonpos.mpr
      (Real.one_le_exp (neg_nonneg.mpr ha.le)))]
  · rfl
end Construct
open MeasureTheory Set Filter WholeReference
open scoped ENNReal Topology BigOperators
namespace Construct
attribute [local instance] msT brT

def path (v : T) : WholeReference.Path := fun n =>
  (wait (v (n,false)),u (v (n,true)))
theorem pm : Measurable path :=
  measurable_pi_lambda _ (fun n =>
    (wm.comp (proj (n,false))).prod_mk (um.comp (proj (n,true))))
def μ : Measure WholeReference.Path := base.map path
theorem mass : μ univ = 1 := by
  rw [μ,Measure.map_apply pm MeasurableSet.univ,preimage_univ,measure_univ]
def cyl (S : Finset ℕ) (a b : ℕ → ℝ) : Set WholeReference.Path :=
  {w | ∀ k ∈ S, (w k).1 ≤ a k ∧ (w k).2 ≤ b k}
theorem event (S : Finset ℕ) (a b : ℕ → ℝ) : MeasurableSet (cyl S a b) := by
  unfold cyl
  simp only [setOf_forall]
  apply MeasurableSet.iInter
  intro k
  apply MeasurableSet.iInter
  intro _
  have h : Measurable (fun x : WholeReference.Path => x k) := measurable_pi_apply k
  exact (measurableSet_le h.fst measurable_const).inter
    (measurableSet_le h.snd measurable_const)
theorem independent (S : Finset ℕ) (a b : ℕ → ℝ) :
    μ (cyl S a b) = ∏ k ∈ S, ENNReal.ofReal (waitCDF 1 (a k) * cdf (b k)) := by
  induction S using Finset.induction_on with
  | empty => simp [cyl,mass]
  | @insert k S hk ih =>
    let P := path ⁻¹' cyl S a b
    let I := {v : C | wait v ≤ a k}
    let J := {v : C | u v ≤ b k}
    have mi : MeasurableSet I := measurableSet_le wm measurable_const
    have mj : MeasurableSet J := measurableSet_le um measurable_const
    have hP (c : Bool) : Away (k,c) P := by
      intro v w hw
      have e (n : ℕ) (hn : n ∈ S) : path v n = path w n := by
        have n0 : n ≠ k := by intro h; apply hk; rwa [← h]
        simp only [path,hw (n,false) (by simp [n0]),hw (n,true) (by simp [n0])]
      change (∀ n ∈ S, (path v n).1 ≤ a n ∧ (path v n).2 ≤ b n) ↔
        (∀ n ∈ S, (path w n).1 ≤ a n ∧ (path w n).2 ≤ b n)
      exact forall_congr' (fun n => forall_congr' (fun hn => by rw [e n hn]))
    have hPI : Away (k,true) (P ∩ {v | v (k,false) ∈ I}) := by
      intro v w hw
      change (v ∈ P ∧ v (k,false) ∈ I) ↔ (w ∈ P ∧ w (k,false) ∈ I)
      rw [hP true v w hw, hw (k,false) (by simp)]
    have e : path ⁻¹' cyl (insert k S) a b =
        (P ∩ {v | v (k,false) ∈ I}) ∩ {v | v (k,true) ∈ J} := by
      ext v
      simp only [P,I,J,mem_preimage,mem_inter_iff,cyl,mem_setOf_eq,Finset.forall_mem_insert,path]
      tauto
    have nn : 0 ≤ waitCDF 1 (a k) := by
      unfold waitCDF
      split
      · exact le_rfl
      · rename_i ha
        rw [neg_mul,one_mul]
        exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (not_lt.mp ha)))
    rw [μ,Measure.map_apply pm (event _ _ _),e,one _ _ J hPI mj,one _ _ I (hP false) mi,
      Finset.prod_insert hk,← ih,μ,Measure.map_apply pm (event _ _ _),
      ENNReal.ofReal_mul nn]
    change base P * volume {v : C | wait v ≤ a k} * volume {v : C | u v ≤ b k} =
      _ * base P
    rw [uniform,expo,mul_assoc,mul_comm]
end Construct
open MeasureTheory Set Filter WholeReference
open scoped ENNReal Topology BigOperators
namespace Construct
attribute [local instance] msT brT

theorem support : ∀ᵐ w ∂μ, ∀ n, (w n).2 ≤ 1 := by
  rw [ae_all_iff]
  intro n
  rw [ae_iff]
  have h : Measurable (fun x : WholeReference.Path => x n) := measurable_pi_apply n
  have m : MeasurableSet {w : WholeReference.Path | ¬(w n).2 ≤ 1} :=
    (measurableSet_le h.snd measurable_const).compl
  rw [μ,Measure.map_apply pm m]
  have e : path ⁻¹' {w : WholeReference.Path | ¬(w n).2 ≤ 1} = ∅ :=
    Set.eq_empty_of_forall_not_mem (fun v hv => hv (u_mem (v (n,true))).2)
  rw [e,measure_empty]

theorem positive : ∀ᵐ w ∂μ, ∀ n, 0 < (w n).1 := by
  rw [ae_all_iff]
  intro n
  have h : μ (cyl {n} (fun _ => 0) (fun _ => 1)) = 0 := by
    rw [independent]
    norm_num [waitCDF]
  have a : ∀ᵐ w ∂μ, w ∉ cyl {n} (fun _ => 0) (fun _ => 1) := by
    rw [ae_iff]; simpa using h
  filter_upwards [support,a] with w hs hw
  by_contra! hn
  exact hw (by simpa [cyl] using And.intro hn (hs n))

theorem grow : ∀ᵐ w ∂μ, ∃ k, 1 < arrival w k := by
  let r := ENNReal.ofReal (waitCDF 1 1 * cdf 1)
  have hr : r < 1 := by
    have e : waitCDF 1 1 * cdf 1 < 1 := by
      norm_num [cdf,waitCDF]
      exact Real.exp_pos _
    exact ENNReal.ofReal_lt_one.mpr e
  let B : Set WholeReference.Path := {w | ∀ k, (w k).1 ≤ 1 ∧ (w k).2 ≤ 1}
  have hz : μ B = 0 := by
    apply le_antisymm _ bot_le
    apply ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr)
    refine eventually_of_forall (fun n => ?_)
    have sub : B ⊆ cyl (Finset.range n) (fun _ => 1) (fun _ => 1) :=
      fun _ hw k _ => hw k
    apply le_trans (measure_mono sub)
    rw [independent,Finset.prod_const,Finset.card_range]
  have hn : ∀ᵐ w ∂μ, w ∉ B := by
    rw [ae_iff]; simpa using hz
  filter_upwards [support,positive,hn] with w hs hp hw
  by_contra! nh
  apply hw
  intro k
  refine ⟨le_trans ?_ (nh k),hs k⟩
  exact Finset.single_le_sum (f:=fun i => (w i).1) (fun i _ => (hp i).le)
    (Finset.mem_range.mpr (Nat.lt_succ_self k))
end Construct
open MeasureTheory Set Filter WholeReference
open scoped ENNReal Topology BigOperators
namespace Construct
set_option autoImplicit false
set_option maxHeartbeats 650000
def p : GParam := ⟨1⟩
def instanceData (μ : Measure WholeReference.Path) : GInput p :=
  ⟨1, 1/8, 1, 1, cdf, fun a => 1-a, 1/2, 1/8, 1, 1, 1/8,
   fun _ => 1, fun _ => none, fun _ => none, fun _ => 1, fun _ => 1, μ⟩
theorem inside (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : cdf x = x := by
  rw [cdf,min_eq_left hx.2,max_eq_right hx.1]
theorem concave : StrictConcaveOn ℝ (Icc (0:ℝ) 1) (fun r => r*(1-r)) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x _ y _ h a b ha hb e
  simp only [smul_eq_mul]
  have prod := mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
  have beq : b = 1-a := by linarith
  rw [beq] at prod ⊢
  linarith only [prod]
theorem rev (t : ℝ) : deriv (fun r : ℝ => r*(1-r)) t = 1-2*t := by
  have e := ((hasDerivAt_id t).mul ((hasDerivAt_id t).const_sub 1)).deriv
  simpa [id, two_mul, sub_eq_add_neg, add_assoc] using e
theorem ok (μ : Measure WholeReference.Path) (h : processLaw (instanceData μ)) :
    legal (instanceData μ) := by
  have de : ∀ v ∈ Icc (0:ℝ) 1, derivWithin cdf (Icc (0:ℝ) 1) v = 1 := by
    intro v hv
    have g : HasDerivWithinAt cdf 1 (Icc (0:ℝ) 1) v :=
      (hasDerivWithinAt_id v _).congr inside (inside v hv)
    exact g.derivWithin (uniqueDiffOn_Icc zero_lt_one _ hv)
  have cf : ContDiffOn ℝ 1 (fun t : ℝ => 1 - cdf t) (Icc 0 1) :=
    contDiffOn_const.sub (contDiffOn_id.congr inside)
  have price : cdf (1/2) = 1/2 := inside _ (by norm_num)
  have rr : revenueRate (instanceData μ) = (fun r : ℝ => r * (1 - r)) := by
    funext r
    simp [revenueRate,instanceData]
  have single (i j : Mark p) (hij : i < j) : False := by
    have e : i = j := Subsingleton.elim (α:=Fin 1) i j
    exact (ne_of_lt hij) e
  refine ⟨by norm_num [instanceData],by norm_num [instanceData],zero_lt_one,zero_lt_one,h,
    ?_,?_,cf,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,⟨⟨0,by decide⟩,rfl⟩,?_,?_⟩
  · intro y
    refine ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _),?_,?_⟩
    · intro e
      exact max_eq_left ((min_le_left _ _).trans e.le)
    · intro e
      exact (congrArg (max (0:ℝ)) (min_eq_right e)).trans (max_eq_right zero_le_one)
  · intro a b hab
    exact max_le_max le_rfl (min_le_min hab le_rfl)
  · intro a ha
    have ht : 1-a ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ha.2,sub_le_self _ ha.1⟩
    exact ⟨ht,by simp [survival,instanceData,inside _ ht]⟩
  · intro v hv
    simp [instanceData,survival,inside v hv]
  · rw [rr]
    exact concave
  · norm_num [instanceData]
  · intro v hv
    change v ∈ Icc (0:ℝ) 1 at hv
    simp only [instanceData,survival,inside v hv,price]
    nlinarith [sq_nonneg (v-1/2)]
  · norm_num [instanceData]
  · norm_num [instanceData,survival,price]
  · exact zero_lt_one
  · exact zero_lt_one
  · norm_num [instanceData]
  · intro v hv
    have g := de v ⟨(by norm_num : (0:ℝ) ≤ 1/2).trans hv.1,hv.2⟩
    exact ⟨g.ge,g.le⟩
  · rw [rr,rev]
    norm_num [instanceData,survival,price]
  · intro i j hij
    exact (single i j hij).elim
  · intro i
    norm_num [instanceData,survival,target,price]
  · intro i j hij
    exact (single i j hij).elim
end Construct
namespace Construct
theorem generated : WholeReference.processLaw (instanceData μ) :=
  ⟨mass,independent,positive.and grow⟩
theorem nonemptyDomain : (WholeReference.model p).accepts (instanceData μ) := ok μ generated
end Construct
theorem R14result : ¬ (∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) :=
  fun h => domainIff.mp h ⟨_,_,Construct.nonemptyDomain⟩
end
#print axioms StoppedPrices.gap
#check StoppedPrices.gap
#print axioms domainIff
#check domainIff
#print axioms Construct.one
#check Construct.one
#print axioms Construct.independent
#check Construct.independent
#print axioms Construct.generated
#check Construct.generated
#print axioms Construct.ok
#check Construct.ok
#print axioms Construct.nonemptyDomain
#check Construct.nonemptyDomain
#print axioms R14result
#check R14result
