import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.MeasureTheory.Constructions.Prod.Integral
import PlanGraph
import GraphTransfer
import Submission
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 6400
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
-- import Mathlib.Analysis.ODE.Gronwall
-- import Mathlib.MeasureTheory.Integral.FundThmCalculus
-- import Mathlib.MeasureTheory.Constructions.Prod.Integral
namespace Limit
open BrownianQueue Finset MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
variable {p : Parameter} {d : Input p}
def shares (u : V p) := (∀ i,0 ≤ u i) ∧ (∑ i,u i)=1
theorem shareBound {u : V p} (h : shares u) (i : I p) : |u i| ≤ 1 := by
  rw [abs_of_nonneg (h.1 i),← h.2]
  exact single_le_sum (fun j _ => h.1 j) (mem_univ i)
def L (d : Input p) (i : I p) := |avg d d.srv i| +
  |avg d d.srv i-avg d d.abd i| * (p.classes:ℝ)
def K (d : Input p) := ∑ i,L d i
theorem Lpos (d : Input p) (i : I p) : 0 ≤ L d i := by unfold L;positivity
theorem lip (d : Input p) (i : I p) (x y : V p) {u : V p} (h : shares u) :
    ‖drift d x u i-drift d y u i‖ ≤ K d * ‖x-y‖ := by
  have sx : |x i-y i| ≤ ‖x-y‖ := norm_le_pi_norm (x-y) i
  have sy : |(∑ j,x j)-(∑ j,y j)| ≤ (p.classes:ℝ)*‖x-y‖ := by
    rw [← Finset.sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    have e : (∑ _ : I p, ‖x-y‖)=(p.classes:ℝ)*‖x-y‖ := by simp [I]
    rw [← e]
    exact Finset.sum_le_sum fun j _ => norm_le_pi_norm (x-y) j
  have sq : |queue x u i-queue y u i| ≤ (p.classes:ℝ)*‖x-y‖ := by
    unfold queue
    rw [← sub_mul,abs_mul]
    apply (mul_le_of_le_one_right (abs_nonneg _) (shareBound h i)).trans
    rw [max_comm (0:ℝ),max_comm (0:ℝ)]
    exact (abs_max_sub_max_le_abs _ _ _).trans sy
  have dEq : drift d x u i-drift d y u i=
      (avg d d.srv i-avg d d.abd i)*(queue x u i-queue y u i)-avg d d.srv i*(x i-y i) := by
    unfold drift;ring
  have a : L d i ≤ K d := single_le_sum (f:=L d) (fun j _ => Lpos d j) (mem_univ i)
  rw [Real.norm_eq_abs,dEq]
  apply le_trans (abs_sub _ _)
  rw [abs_mul,abs_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right a (norm_nonneg _))
  unfold L
  rw [add_mul,mul_assoc,add_comm]
  exact add_le_add (mul_le_mul_of_nonneg_left sx (abs_nonneg _))
    (mul_le_mul_of_nonneg_left sq (abs_nonneg _))

theorem zeroByIntegral (f : ℝ → ℝ) (hc : Continuous f) (n : ∀ t,0 ≤ f t)
    (k : ℝ) (h : ∀ t,0 ≤ t → f t ≤ k * ∫ r in (0:ℝ)..t,f r) (T : ℝ) (ht : 0 ≤ T) :
    f T=0 := by
  let F := fun t : ℝ => ∫ r in (0:ℝ)..t,f r
  have g (t : ℝ) : HasDerivAt F (f t) t := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable _ _) hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have b (t : ℝ) (e : t ∈ Ico (0:ℝ) T) : ‖f t‖ ≤ k*‖F t‖ + 0 := by
    have q : 0 ≤ F t := intervalIntegral.integral_nonneg e.1 (fun x _ => n x)
    rw [Real.norm_eq_abs,abs_of_nonneg (n t),Real.norm_eq_abs,abs_of_nonneg q,add_zero]
    exact h t e.1
  have c : ContinuousOn F (Icc 0 T) := fun t _ => (g t).continuousAt.continuousWithinAt
  have z := norm_le_gronwallBound_of_norm_deriv_right_le c
    (fun t _ => (g t).hasDerivWithinAt) (δ:=0) (by simp [F]) b T ⟨ht,le_rfl⟩
  rw [gronwallBound_ε0_δ0] at z
  have e := norm_le_zero_iff.mp z
  have a : f T ≤ k*F T := h T ht
  rw [e,mul_zero] at a
  exact le_antisymm a (n T)

def rate (d : Input p) (a : Decision p) (w : p.Outcome) (i : I p) :=
  fun r : ℝ => drift d (a.x r.toNNReal w) (a.u r.toNNReal w) i
def path (d : Input p) (a : Decision p) (w : p.Outcome) :=
  Continuous (fun t => a.x t w) ∧ ∀ (t : ℝ≥0) (i : I p),
    IntegrableOn (rate d a w i) (Icc 0 (t:ℝ)) ∧
    a.x t w i=d.initial i+(∫ r in Icc 0 (t:ℝ),rate d a w i r)+d.noise t w i
theorem unique (d : Input p) (a b : Decision p) (w : p.Outcome)
    (s : ∀ t,shares (a.u t w)) (u : a.u=b.u) (ha : path d a w) (hb : path d b w) :
    ∀ t,a.x t w=b.x t w := by
  let f := fun r : ℝ => ‖a.x r.toNNReal w-b.x r.toNNReal w‖
  have c : Continuous f :=
    ((ha.1.comp continuous_real_toNNReal).sub (hb.1.comp continuous_real_toNNReal)).norm
  have k := K d
  have pos : 0 ≤ K d := Finset.sum_nonneg fun j _ => Lpos d j
  have bound (t : ℝ) (ht : 0 ≤ t) : f t ≤ K d * ∫ r in (0:ℝ)..t,f r := by
    let T := t.toNNReal
    have hT : (T:ℝ)=t := Real.coe_toNNReal _ ht
    rw [intervalIntegral.integral_of_le ht,← integral_Icc_eq_integral_Ioc,← integral_mul_left]
    apply (pi_norm_le_iff_of_nonneg (integral_nonneg (fun _ => mul_nonneg pos (norm_nonneg _)))).mpr
    intro i
    obtain ⟨l,r⟩ := ha.2 T i
    obtain ⟨m,n⟩ := hb.2 T i
    rw [hT] at l r m n
    change ‖a.x T w i-b.x T w i‖ ≤ _
    rw [r,n,add_sub_add_right_eq_sub,add_sub_add_left_eq_sub,← integral_sub l m]
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono (l.sub m).norm ((continuous_const.mul c).continuousOn.integrableOn_Icc)
    intro z
    change ‖rate d a w i z-rate d b w i z‖ ≤ _
    unfold rate
    rw [← u]
    exact lip d i _ _ (s _)
  intro t
  have e := zeroByIntegral f c (fun _ => norm_nonneg _) (K d) bound t t.2
  simpa [f,sub_eq_zero] using e
theorem uniqueness (d : Input p) (a b : Decision p) (h : dynamics d a)
    (e : a.u=b.u) (k : ∀ᵐ w ∂d.law,path d b w) :
    ∀ᵐ w ∂d.law,∀ t,a.x t w=b.x t w := by
  filter_upwards [h.2.2.2.2,k] with w l m
  exact unique d a b w (fun t => h.2.2.1 t w) e l m

set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 40000
def cost (d : Input p) (x u : V p) :=
  d.charge*(Real.sqrt (∑ i, (queue x u i)^2))^d.power
theorem costC (hd : (gold p).accepts d) :
    Continuous (fun v : V p × V p => cost d v.1 v.2) := by
  have pos : 0 ≤ d.power := zero_le_one.trans hd.2.2.2.1
  unfold cost queue
  apply continuous_const.mul
  apply Continuous.rpow_const _ (fun _ => Or.inr pos)
  apply Continuous.sqrt
  apply continuous_finset_sum
  intro i _
  apply Continuous.pow
  apply Continuous.mul
  · apply Continuous.max continuous_const
    apply continuous_finset_sum
    intro j _
    exact (continuous_apply j).comp continuous_fst
  · exact (continuous_apply i).comp continuous_snd
theorem costP (hd : (gold p).accepts d) (x u : V p) : 0 ≤ cost d x u := by
  have c := hd.2.2.1
  unfold cost; positivity
theorem costBound (hd : (gold p).accepts d) (x u : V p) (h : shares u) :
    cost d x u ≤ cost d x (fun _ => 1) := by
  apply mul_le_mul_of_nonneg_left _ hd.2.2.1.le
  apply Real.rpow_le_rpow (Real.sqrt_nonneg _) _ (zero_le_one.trans hd.2.2.2.1)
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  have g : u i ≤ 1 := (le_abs_self _).trans (shareBound h i)
  exact pow_le_pow_left (mul_nonneg (le_max_left _ _) (h.1 i))
    (mul_le_mul_of_nonneg_left g (le_max_left _ _)) _
theorem bounded (hd : (gold p).accepts d) (a : Decision p) (ha : dynamics d a) (T : ℝ) :
    ∀ᵐ w ∂d.law,IntegrableOn (running d a w) (Icc 0 T) := by
  filter_upwards [ha.2.2.2.2] with w hw
  have hx := hw.1.comp continuous_real_toNNReal
  let f := fun r : ℝ => cost d (a.x r.toNNReal w) (fun _ => 1)
  have hc : Continuous (fun _ : ℝ => (fun _ : I p => (1:ℝ))) := continuous_const
  have fc := (costC hd).comp (hx.prod_mk hc)
  have c : Continuous f := fc
  have s : Measurable (fun r : ℝ => a.u r.toNNReal w) :=
    ha.2.1.comp (continuous_real_toNNReal.measurable.prod_mk (measurable_const (a:=w)))
  have mm := (costC hd).measurable.comp (hx.measurable.prod_mk s)
  have m : Measurable (running d a w) := mm
  apply (c.continuousOn.integrableOn_Icc (a:=0) (b:=T)).mono' m.aestronglyMeasurable
  apply ae_of_all
  intro r
  change ‖cost d (a.x r.toNNReal w) (a.u r.toNNReal w)‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (costP hd _ _)]
  exact costBound hd _ _ (ha.2.2.1 _ _)

theorem hist (hd : (gold p).accepts d) {a : Decision p} (h : dynamics d a) (t : ℝ≥0) :
    history d a.u t ≤ p.events := by
  have brown := hd.2.2.2.2.2
  unfold history
  apply sup_le
  · exact MeasurableSpace.generateFrom_le fun e he => brown.2.1 e he
  apply iSup_le;intro r;apply iSup_le;intro _
  have hu : Measurable (a.u r) := h.2.1.comp (measurable_const.prod_mk measurable_id)
  exact sup_le hu.comap_le (brown.2.2.1 r).comap_le

def total (d : Input p) (a : Decision p) (T : ℝ) (w : p.Outcome) :=
  ∫ r in Icc 0 T,running d a w r
theorem meas (hd : (gold p).accepts d) (a : Decision p) (h : dynamics d a) (T : ℝ) :
    Measurable (total d a T) := by
  have brown := hd.2.2.2.2.2
  let good := {w | Continuous (fun t => a.x t w)}
  have full : d.law goodᶜ=0 := by
    change ∀ᵐ w ∂d.law,Continuous (fun t => a.x t w)
    filter_upwards [h.2.2.2.2] with w e;exact e.1
  have hg : MeasurableSet good := by simpa only [compl_compl] using (brown.2.1 _ full).compl
  let y := fun t => good.indicator (a.x t)
  have c (w : p.Outcome) : Continuous (fun t => y t w) := by
    by_cases hw : w ∈ good
    · simpa only [y,indicator_of_mem hw] using (show Continuous (fun t => a.x t w) from hw)
    · simp only [y,indicator_of_not_mem hw]; exact continuous_const
  have sm (t : ℝ≥0) : Measurable (y t) :=
    ((h.1 t).mono (hist hd h t) le_rfl).indicator hg
  have vm := measurable_uncurry_of_continuous_of_measurable c sm
  let f := fun r : ℝ => fun w => cost d (y r.toNNReal w) (a.u r.toNNReal w)
  have my : Measurable (fun z : ℝ × p.Outcome => (z.1.toNNReal,z.2)) :=
    (continuous_real_toNNReal.measurable.comp measurable_fst).prod_mk measurable_snd
  have vm2 := (costC hd).measurable.comp (vm.prod_mk h.2.1)
  have vm3 := vm2.comp my
  have fm : Measurable (Function.uncurry f) := vm3
  let g := fun w => ∫ r in Icc 0 T,f r w
  have gm : Measurable g := fm.stronglyMeasurable.integral_prod_left.measurable
  intro s hs
  have e : total d a T ⁻¹' s = (good ∩ g ⁻¹' s) ∪ (goodᶜ ∩ total d a T ⁻¹' s) := by
    ext w
    by_cases hw : w ∈ good
    · have v : g w=total d a T w := by
        simp only [g,f,y,indicator_of_mem hw,total]
        rfl
      simp only [Set.mem_union,Set.mem_inter_iff,Set.mem_preimage,mem_compl_iff,hw,v]
      tauto
    · simp [hw]
  rw [e]
  exact (hg.inter (gm hs)).union (brown.2.1 _ (measure_mono_null (Set.inter_subset_left _ _) full))
-- Interpret "process" with the joint measurability convention of the public
-- Lean interface. Pointwise measurability alone is not asserted to imply it.
def admissible (d : Input p) (u x : Process p) :=
  Measurable (Function.uncurry u) ∧ (∀ t w,shares (u t w)) ∧ independent d u ∧
  (∀ t,@Measurable _ _ (history d u t) _ (x t)) ∧
  (∀ᵐ w ∂d.law,path d ⟨u,x⟩ w ∧ x 0 w=d.initial) ∧
  (∀ y : Process p,(∀ᵐ w ∂d.law,path d ⟨u,y⟩ w) → ∀ᵐ w ∂d.law,∀ t,x t w=y t w) ∧
  ∀ T : ℝ, 0 < T →
    (∀ᵐ w ∂d.law,IntegrableOn (running d ⟨u,x⟩ w) (Icc 0 T)) ∧ Measurable (total d ⟨u,x⟩ T)
theorem same (hd : (gold p).accepts d) (a : Decision p) :
    dynamics d a ↔ admissible d a.u a.x := by
  constructor
  · intro h
    refine ⟨h.2.1,h.2.2.1,h.2.2.2.1,h.1,?_,fun y => uniqueness d a ⟨a.u,y⟩ h rfl,
      fun T _ => ⟨bounded hd a h T,meas hd a h T⟩⟩
    filter_upwards [h.2.2.2.2,hd.2.2.2.2.2.2.2.2.1] with w hs hw
    refine ⟨hs,?_⟩
    funext i
    have e := (hs.2 0 i).2
    rw [hw.1] at e
    simpa [integral_Icc_eq_integral_Ioc] using e
  · rintro ⟨j,k,n,f,t,_⟩
    refine ⟨f,j,k,n,?_⟩
    filter_upwards [t] with w hw;exact hw.1
def goal (d : Input p) (a : Decision p) : ℝ≥0∞ :=
  limsup (fun T : ℝ => (∫⁻ w, ENNReal.ofReal (total d a T w) ∂d.law)/ENNReal.ofReal T) atTop
theorem score (hd : (gold p).accepts d) (a : Decision p) (h : dynamics d a) :
    goal d a = performance d a := by
  apply limsup_congr
  apply eventually_of_forall
  intro T
  apply congrArg (fun q : ℝ≥0∞ => q/ENNReal.ofReal T)
  apply lintegral_congr_ae
  filter_upwards [bounded hd a h T] with w hw
  exact ofReal_integral_eq_lintegral_ofReal hw (ae_of_all _ (fun t => costP hd _ _))
def original (p : Parameter) : ModelJudge.Model (Input p) (Process p) ℝ≥0∞ where
  Raw := fun _ => Process p × Process p
  accepts := fun _ => True
  feasible := fun d z => admissible d z.1 z.2
  observe := fun _ z => z.1
  value := fun d z => goal d ⟨z.1,z.2⟩
  sense := .min
end Limit
open Limit
theorem effective (p : GParam) : PlanGraph.Equivalent (gold p) (original p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd a ha
    exact ⟨(a.u,a.x),(same hd a).mp ha,rfl,score hd a ha⟩
  · rintro d hd ⟨u,x⟩ h
    let a : BrownianQueue.Decision p := ⟨u,x⟩
    have k := (same hd a).mpr h
    exact ⟨a,k,rfl,(score hd a k).symm⟩
/- The physical control is required to be a random variable at each time.
    The two integrations in the Chinese objective are sequential, first
    by time on each path, then over outcomes. No product measurability of
    the controls or regularity of the paths of controls is imposed. -/
namespace Sections
open BrownianQueue Limit Finset MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
variable {p : Parameter} {d : Input p}
def process (u : Process p) := ∀ t, Measurable (u t)
def cash (d : Input p) (a : Decision p) :=
  ∀ T : ℝ, 0 < T →
    (∀ᵐ w ∂d.law, AEStronglyMeasurable (running d a w) (volume.restrict (Icc 0 T))) ∧
    Measurable (total d a T)
def dynamicsOf (d : Input p) (a : Decision p) :=
  (∀ t, @Measurable _ _ (history d a.u t) _ (a.x t)) ∧ process a.u ∧
  (∀ t w, shares (a.u t w)) ∧ independent d a.u ∧
  (∀ᵐ w ∂d.law, path d a w) ∧ cash d a
def raw (d : Input p) (u x : Process p) :=
  process u ∧ (∀ t w, shares (u t w)) ∧ independent d u ∧
  (∀ t, @Measurable _ _ (history d u t) _ (x t)) ∧
  (∀ᵐ w ∂d.law, path d ⟨u,x⟩ w ∧ x 0 w = d.initial) ∧
  (∀ y : Process p, (∀ᵐ w ∂d.law,path d ⟨u,y⟩ w) → ∀ᵐ w ∂d.law, ∀ t, x t w = y t w) ∧
  ∀ T : ℝ, 0 < T →
    (∀ᵐ w ∂d.law, IntegrableOn (running d ⟨u,x⟩ w) (Icc 0 T)) ∧
    Measurable (total d ⟨u,x⟩ T)
theorem boundedCost (hd : (gold p).accepts d) (a : Decision p)
    (ha : dynamicsOf d a) (T : ℝ) (hT : 0 < T) :
    ∀ᵐ w ∂d.law, IntegrableOn (running d a w) (Icc 0 T) := by
  filter_upwards [ha.2.2.2.2.1,(ha.2.2.2.2.2 T hT).1] with w hw m
  have hx := hw.1.comp continuous_real_toNNReal
  let f := fun r : ℝ => cost d (a.x r.toNNReal w) (fun _ => 1)
  have hc : Continuous (fun _ : ℝ => (fun _ : I p => (1:ℝ))) := continuous_const
  have fc := (costC hd).comp (hx.prod_mk hc)
  have c : Continuous f := fc
  apply (c.continuousOn.integrableOn_Icc (a:=0) (b:=T)).mono' m
  apply ae_of_all
  intro r
  change ‖cost d (a.x r.toNNReal w) (a.u r.toNNReal w)‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (costP hd _ _)]
  exact costBound hd _ _ (ha.2.2.1 _ _)
theorem strong (hd : (gold p).accepts d) (a : Decision p) :
    dynamicsOf d a ↔ raw d a.u a.x := by
  constructor
  · intro h
    refine ⟨h.2.1,h.2.2.1,h.2.2.2.1,h.1,?_,?_,
      fun T ht => ⟨boundedCost hd a h T ht,(h.2.2.2.2.2 T ht).2⟩⟩
    · filter_upwards [h.2.2.2.2.1,hd.2.2.2.2.2.2.2.2.1] with w hs hw
      refine ⟨hs,?_⟩
      funext i
      have e := (hs.2 0 i).2
      rw [hw.1] at e
      simpa [integral_Icc_eq_integral_Ioc] using e
    · intro y k
      filter_upwards [h.2.2.2.2.1,k] with w hw hy
      exact Limit.unique d a ⟨a.u,y⟩ w (fun t => h.2.2.1 t w) rfl hw hy
  · rintro ⟨u,s,n,m,r,_,g⟩
    refine ⟨m,u,s,n,?_,?_⟩
    · filter_upwards [r] with w hw; exact hw.1
    · intro T ht
      refine ⟨?_,(g T ht).2⟩
      filter_upwards [(g T ht).1] with w hw
      exact hw.aestronglyMeasurable
theorem sameCost (hd : (gold p).accepts d) (a : Decision p) (h : dynamicsOf d a) :
    goal d a = performance d a := by
  apply limsup_congr
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
  apply congrArg (fun q : ℝ≥0∞ => q/ENNReal.ofReal T)
  apply lintegral_congr_ae
  filter_upwards [boundedCost hd a h T ht] with w hw
  exact ofReal_integral_eq_lintegral_ofReal hw (ae_of_all _ (fun t => costP hd _ _))
theorem fromJoint (hd : (gold p).accepts d) (a : Decision p) (h : dynamics d a) :
    dynamicsOf d a := by
  refine ⟨h.1,fun t => h.2.1.comp (measurable_const.prod_mk measurable_id),
    h.2.2.1,h.2.2.2.1,h.2.2.2.2,?_⟩
  intro T ht
  refine ⟨?_,meas hd a h T⟩
  filter_upwards [bounded hd a h T] with w hw
  exact hw.aestronglyMeasurable
def paper (p : Parameter) : ModelJudge.Model (Input p) (Process p) ℝ≥0∞ :=
  {gold p with feasible := dynamicsOf}
def manuscript (p : Parameter) : ModelJudge.Model (Input p) (Process p) ℝ≥0∞ :=
  {Limit.original p with feasible := fun d z => raw d z.1 z.2}
theorem equivalent (p : GParam) : PlanGraph.Equivalent (paper p) (manuscript p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd a h
    exact ⟨(a.u,a.x),(strong hd a).mp h,rfl,sameCost hd a h⟩
  · rintro d hd ⟨u,x⟩ h
    let a : Decision p := ⟨u,x⟩
    have k := (strong hd a).mpr h
    exact ⟨a,k,rfl,(sameCost hd a k).symm⟩
end Sections
end
#print axioms Limit.unique
#print axioms Sections.boundedCost
#print axioms Sections.strong
#print axioms Sections.sameCost
#print axioms Sections.fromJoint
#print axioms Sections.equivalent
#check Sections.equivalent

#check Limit.unique
#check Sections.boundedCost
#check Sections.strong
#check Sections.sameCost
#check Sections.fromJoint
#check Sections.equivalent
