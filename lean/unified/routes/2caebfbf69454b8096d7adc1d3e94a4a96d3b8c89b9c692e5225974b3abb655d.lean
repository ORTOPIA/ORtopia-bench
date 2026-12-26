import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Probability.Process.Adapted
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
-- import Mathlib.Probability.Process.Adapted
namespace Regulator
open WorkloadDiffusionScopes MeasureTheory Filter Set
open scoped ENNReal BigOperators Topology
def frozen (F R : ℝ → ℝ) := ∀ a b, 0 ≤ a → a ≤ b →
  (∀ s ∈ Icc a b, 0 < F s) → R a = R b
def contact (F R : ℝ → ℝ) := ∃ g : StieltjesFunction,
  (∀ s, 0 ≤ s → g s = R s) ∧
  ∀ t, 0 ≤ t → (∫⁻ s in Ioc 0 t, {u | 0 < F (max 0 u)}.indicator 1 s ∂g.measure) = 0

theorem extend {F : ℝ → ℝ} (h : ContinuousOn F (Ici 0)) :
    Continuous (fun t => F (max 0 t)) :=
  h.comp_continuous (continuous_const.max continuous_id) (fun t => mem_Ici.mpr (le_max_left 0 t))

theorem boundary {F R : ℝ → ℝ} (f : ContinuousOn F (Ici 0))
    (r : ContinuousOn R (Ici 0)) (m : MonotoneOn R (Ici 0)) :
    contact F R ↔ frozen F R := by
  have hF := extend f
  have e : IsOpen {u | 0 < F (max 0 u)} := isOpen_lt continuous_const hF
  constructor
  · rintro ⟨g,agree,zero⟩ a b ha ab away
    have hz := zero b (ha.trans ab)
    rw [lintegral_indicator_one e.measurableSet,Measure.restrict_apply e.measurableSet] at hz
    have van : g.measure (Ioc a b) = 0 := by
      apply measure_mono_null _ hz
      intro x hx
      have pos : 0 < x := lt_of_le_of_lt ha hx.1
      exact ⟨by simpa [max_eq_right pos.le] using away x ⟨hx.1.le,hx.2⟩,pos,hx.2⟩
    rw [g.measure_Ioc,agree a ha,agree b (ha.trans ab),ENNReal.ofReal_eq_zero,sub_nonpos] at van
    exact le_antisymm (m ha (ha.trans ab) ab) van
  · intro stop
    let g : StieltjesFunction := ⟨fun s => R (max 0 s),
      fun a b hab => m (mem_Ici.mpr (le_max_left 0 a)) (mem_Ici.mpr (le_max_left 0 b)) (max_le_max_left 0 hab),
      fun _ => (extend r).continuousAt.continuousWithinAt⟩
    have agree : ∀ a, 0 ≤ a → g a = R a := fun a ha => congrArg R (max_eq_right ha)
    refine ⟨g,agree,?_⟩
    intro t _
    rw [lintegral_indicator_one e.measurableSet,Measure.restrict_apply e.measurableSet]
    apply measure_null_of_locally_null
    intro x hx
    have G : {u | 0 < F (max 0 u)} ∩ Ioi 0 ∈ 𝓝 x :=
      inter_mem (e.mem_nhds hx.1) (lt_mem_nhds hx.2.1)
    obtain ⟨a,b,hab,hn,hsub⟩ := exists_Icc_mem_subset_of_mem_nhds G
    have h := Icc_mem_nhds_iff.mp hn
    have ab := (h.1.trans h.2).le
    have pos : 0 < a := (hsub ⟨le_rfl,ab⟩).2
    have same : R a = R b := by
      apply stop a b pos.le ab
      intro u hu
      have z : 0 < F (max 0 u) := (hsub hu).1
      rwa [max_eq_right (pos.le.trans hu.1)] at z
    refine ⟨Ioc a b,mem_nhdsWithin_of_mem_nhds (Ioc_mem_nhds h.1 h.2),?_⟩
    rw [g.measure_Ioc,agree a pos.le,agree b (pos.le.trans ab),same,sub_self,ENNReal.ofReal_zero]

theorem tail (f : ℝ → ℝ≥0∞) :
    sInf (Set.range fun z : ℝ => sSup (Set.range fun t => if t > max z 0 then f t else 0)) =
    limsup f atTop := by
  rw [Filter.limsup_eq]
  apply le_antisymm
  · apply le_sInf
    intro b hb
    obtain ⟨z,hz⟩ := eventually_atTop.1 hb
    refine le_trans (sInf_le (Set.mem_range_self z)) ?_
    apply sSup_le
    rintro _ ⟨t,rfl⟩
    dsimp only
    split
    next h => exact hz t ((le_max_left _ _).trans h.le)
    next => exact zero_le _
  · apply le_sInf
    rintro _ ⟨z,rfl⟩
    apply sInf_le
    filter_upwards [eventually_gt_atTop (max z 0)] with t h
    exact le_sSup (Set.mem_range.mpr ⟨t,if_pos h⟩)

variable {p : GParam}
def history (d : GInput p) (t : ℝ) (w : p.Sample) := fun s : ℝ => d.noise w (min t (max 0 s))
def adapted (d : GInput p) (x : Process p) := ∀ t : ℝ, 0 ≤ t →
  @Measurable _ _ (MeasurableSpace.comap (history d t) inferInstance) _ (fun w => x w t)
def market (d : GInput p) := ∑ i,d.unrestricted i
def weight (d : GInput p) (i : I p) := market d/d.service i
def rate (d : GInput p) (i : I p) := d.fullCapacity i/market d
def cap (d : GInput p) := ∑ i,weight d i*rate d i*d.lead i*Real.sqrt (market d)
def shift (d : GInput p) :=
  ∑ i, weight d i*(d.unrestricted i-d.fullCapacity i)/Real.sqrt (market d)
def variance (d : GInput p) := ∑ i, (1+d.variation i)*(weight d i)^2*rate d i
def charge (d : GInput p) := 1 / ∑ i, weight d i*(∑ j, d.inverseA i j*weight d j)
def rush (d : GInput p) :=
  if h : 0<p.classes then
    let i : I p := ⟨p.classes-1,Nat.sub_lt h (by decide)⟩
    d.expedite i*Real.sqrt (market d)*d.service i/market d
  else 0

def valid (d : GInput p) (x : Run p) :=
  Measurable x.policy.drift ∧ (∀ z ∈ Icc 0 (cap d), -d.limit ≤ x.policy.drift z ∧ x.policy.drift z ≤ d.limit) ∧
  adapted d x.work ∧ adapted d x.lower ∧ adapted d x.upper ∧
  Measurable (fun z : p.Sample × ℝ => x.work z.1 (max 0 z.2)) ∧
  ∀ᵐ w ∂d.law, let W := x.work w
               let L := x.lower w
               let U := x.upper w
               W 0=0 ∧ L 0=0 ∧ U 0=0 ∧
               ContinuousOn W (Ici 0) ∧ ContinuousOn L (Ici 0) ∧ ContinuousOn U (Ici 0) ∧
               MonotoneOn L (Ici 0) ∧ MonotoneOn U (Ici 0) ∧
               (∀ t, 0≤t → 0≤W t ∧ W t≤cap d ∧
                 W t = -(∫ s in Ioc 0 t, x.policy.drift (W s) ∂StieltjesFunction.id.measure) +
                    Real.sqrt (variance d)*d.noise w t + L t-U t) ∧
               contact W L ∧ contact (fun s => cap d-W s) U

theorem reflected (d : GInput p) (x : Run p) : valid d x ↔ (gold p).feasible d x := by
  constructor
  · rintro ⟨a,b,c,e,f,g,h⟩
    refine ⟨a,b,c,e,f,g,?_⟩
    filter_upwards [h] with w hw
    obtain ⟨l,r,y,F,L,U,m,n,k,left,right⟩ := hw
    have left' := (boundary F L m).mp left
    have right' := (boundary (continuousOn_const.sub F) U n).mp right
    refine ⟨l,r,y,F,L,U,m,n,k,?_⟩
    intro a b ha ab
    exact ⟨left' a b ha ab,fun s => right' a b ha ab (fun t ht => sub_pos.mpr (s t ht))⟩
  · rintro ⟨a,b,c,e,f,g,h⟩
    refine ⟨a,b,c,e,f,g,?_⟩
    filter_upwards [h] with w hw
    obtain ⟨l,r,y,F,L,U,m,n,k,hold⟩ := hw
    refine ⟨l,r,y,F,L,U,m,n,k,(boundary F L m).mpr ?_,
       (boundary (continuousOn_const.sub F) U n).mpr ?_⟩
    · exact fun a b ha ab => (hold a b ha ab).1
    · exact fun a b ha ab s => (hold a b ha ab).2 (fun t ht => sub_pos.mp (s t ht))

def period (d : GInput p) (x : Run p) (t : ℝ) :=
  (∫⁻ w, (∫⁻ s in Ioc 0 t, ENNReal.ofReal (charge d*(x.policy.drift (x.work w s)+shift d)^2)
      ∂StieltjesFunction.id.measure) + ENNReal.ofReal (rush d*x.upper w t) ∂d.law) / ENNReal.ofReal t
def original (p : GParam) : ModelJudge.Model (GInput p) Plan ℝ≥0∞ where
  Raw := fun _ => Run p
  accepts := fun d => (gold p).accepts d
  feasible := valid
  observe := fun d x => ⟨fun v => if v ∈ Icc 0 (cap d) then x.policy.drift v else 0⟩
  value := fun d x => sInf (Set.range fun z : ℝ =>
    sSup (Set.range fun t => if t > max z 0 then period d x t else 0))
  sense := .min
end Regulator
open Regulator WorkloadDiffusionScopes
theorem projectedCase (p : GParam) : PlanGraph.Equivalent (gold p) (original p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d _ x h => ⟨x,(reflected d x).mpr h,rfl,tail (period d x)⟩
  · exact fun d _ x h => ⟨x,(reflected d x).mp h,rfl,(tail (period d x)).symm⟩

namespace FullNoise
open Regulator WorkloadDiffusionScopes MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology
abbrev Time := Set.Ici (0:ℝ)
variable {p : GParam}
abbrev Family (p : GParam) := Filtration Time p.sigma
def measurableAt (F : Family p) (x : Process p) :=
  Adapted F (fun t w => x w t.val)
def completeAtZero (F : Family p) (d : GInput p) :=
  ∀ A : Set p.Sample, (∀ᵐ w ∂d.law, w ∈ A) → ∀ t, MeasurableSet[F t] A
def timed (F : Family p) (x : Process p) (g : ℝ → ℝ) (d : GInput p) :=
  ∃ y : Time → p.Sample → ℝ, ProgMeasurable F y ∧ ∀ᵐ w ∂d.law, ∀ t : Time, y t w = g (x w t.val)

/-- Adapted continuous workload gives a progressively measurable control
    up to indistinguishability in the usual augmentation. No right-limit
    assumption on the feedback map is used. -/
theorem causal {F : Family p} {d : GInput p} {x : Process p} {g : ℝ → ℝ}
    (hf : completeAtZero F d) (ha : measurableAt F x) (hg : Measurable g)
    (hc : ∀ᵐ w ∂d.law, ContinuousOn (x w) (Ici 0)) : timed F x g d := by
  let A := {w | ContinuousOn (x w) (Ici 0)}
  let u := fun t : Time => A.indicator (fun w => x w t.val)
  have au : Adapted F u := fun t => (ha t).indicator (hf A hc t)
  have cu : ∀ w, Continuous (fun t : Time => u t w) := by
    intro w
    by_cases h : w ∈ A
    · have c : ContinuousOn (x w) (Ici 0) := h
      simp only [u,Set.indicator_of_mem h]
      exact continuousOn_iff_continuous_restrict.mp c
    · simp only [u,Set.indicator_of_not_mem h]
      exact continuous_const
  have pg := au.progMeasurable_of_continuous cu
  refine ⟨fun t w => g (u t w),?_,?_⟩
  · intro t
    exact (hg.comp (pg t).measurable).stronglyMeasurable
  · filter_upwards [hc] with w hw
    intro t
    simp only [u,Set.indicator_of_mem (show w ∈ A from hw)]

/-- X is the original vector path. The projection is only a driver of
    the dynamics. In particular the process filtration is NOT compressed. -/
abbrev DriverVector (p : GParam) := I p → Process p
def unscaled (d : GInput p) (X : DriverVector p) (w : p.Sample) (t : ℝ) :=
  ∑ i, Regulator.weight d i * Real.sqrt (Regulator.rate d i * (1+d.variation i)) * X i w t
def standard (d : GInput p) (X : DriverVector p) (w : p.Sample) (t : ℝ) :=
  (Real.sqrt (Regulator.variance d))⁻¹ * unscaled d X w t
theorem restoreNoise (d : GInput p) (X : DriverVector p) (w : p.Sample) (t : ℝ)
    (hq : 0 < Regulator.variance d) :
    Real.sqrt (Regulator.variance d) * standard d X w t = unscaled d X w t := by
  rw [standard,← mul_assoc,mul_inv_cancel (Real.sqrt_pos.mpr hq).ne',one_mul]
def raw (F : Family p) (X : DriverVector p) (d : GInput p) (x : Run p) :=
  Measurable x.policy.drift ∧ (∀ z ∈ Icc 0 (cap d), -d.limit ≤ x.policy.drift z ∧ x.policy.drift z ≤ d.limit) ∧
  measurableAt F x.work ∧ measurableAt F x.lower ∧ measurableAt F x.upper ∧
  Measurable (fun z : p.Sample × ℝ => x.work z.1 (max 0 z.2)) ∧
  ∀ᵐ w ∂d.law, let W := x.work w
               let L := x.lower w
               let U := x.upper w
               W 0=0 ∧ L 0=0 ∧ U 0=0 ∧
               ContinuousOn W (Ici 0) ∧ ContinuousOn L (Ici 0) ∧ ContinuousOn U (Ici 0) ∧
               MonotoneOn L (Ici 0) ∧ MonotoneOn U (Ici 0) ∧
               (∀ t, 0≤t → 0≤W t ∧ W t≤cap d ∧
                 W t = -(∫ s in Ioc 0 t, x.policy.drift (W s) ∂StieltjesFunction.id.measure) +
                    Real.sqrt (variance d)*standard d X w t + L t-U t) ∧
               contact W L ∧ contact (fun s => cap d-W s) U

def physical (F : Family p) (X : DriverVector p) (d : GInput p) (x : Run p) :=
  Measurable x.policy.drift ∧ (∀ z ∈ Icc 0 (cap d), -d.limit ≤ x.policy.drift z ∧ x.policy.drift z ≤ d.limit) ∧
  measurableAt F x.work ∧ measurableAt F x.lower ∧ measurableAt F x.upper ∧
  Measurable (fun z : p.Sample × ℝ => x.work z.1 (max 0 z.2)) ∧
  ∀ᵐ w ∂d.law, let W := x.work w
               let L := x.lower w
               let U := x.upper w
               W 0=0 ∧ L 0=0 ∧ U 0=0 ∧
               ContinuousOn W (Ici 0) ∧ ContinuousOn L (Ici 0) ∧ ContinuousOn U (Ici 0) ∧
               MonotoneOn L (Ici 0) ∧ MonotoneOn U (Ici 0) ∧
               (∀ t, 0≤t → 0≤W t ∧ W t≤cap d ∧
                 W t = -(∫ s in Ioc 0 t, x.policy.drift (W s) ∂StieltjesFunction.id.measure) +
                    unscaled d X w t + L t-U t) ∧
               ∀ a b, 0≤a → a≤b →
                 ((∀ s ∈ Set.Icc a b, 0<W s) → L a=L b) ∧
                 ((∀ s ∈ Set.Icc a b, W s<cap d) → U a=U b)
theorem reflected (F : Family p) (X : DriverVector p) (d : GInput p) (x : Run p) (hq : 0 < variance d) : raw F X d x ↔ physical F X d x := by
  unfold raw physical
  simp only [restoreNoise _ _ _ _ hq]
  constructor
  · rintro ⟨a,b,c,e,f,g,h⟩
    refine ⟨a,b,c,e,f,g,?_⟩
    filter_upwards [h] with w hw
    obtain ⟨l,r,y,F,L,U,m,n,k,left,right⟩ := hw
    have left' := (boundary F L m).mp left
    have right' := (boundary (continuousOn_const.sub F) U n).mp right
    refine ⟨l,r,y,F,L,U,m,n,k,?_⟩
    intro a b ha ab
    exact ⟨left' a b ha ab,fun s => right' a b ha ab (fun t ht => sub_pos.mpr (s t ht))⟩
  · rintro ⟨a,b,c,e,f,g,h⟩
    refine ⟨a,b,c,e,f,g,?_⟩
    filter_upwards [h] with w hw
    obtain ⟨l,r,y,F,L,U,m,n,k,hold⟩ := hw
    refine ⟨l,r,y,F,L,U,m,n,k,(boundary F L m).mpr ?_,
       (boundary (continuousOn_const.sub F) U n).mpr ?_⟩
    · exact fun a b ha ab => (hold a b ha ab).1
    · exact fun a b ha ab s => (hold a b ha ab).2 (fun t ht => sub_pos.mp (s t ht))


def paper (p : GParam) (F : Family p) (X : DriverVector p) :=
  {gold p with
    accepts := fun d => (gold p).accepts d ∧ completeAtZero F d ∧ 0 < variance d ∧
      ∀ w t, d.noise w t = standard d X w t
    feasible := physical F X}
def submittedRun (p : GParam) (F : Family p) (X : DriverVector p) :=
  {original p with feasible := fun d x => raw F X d x ∧ timed F x.work x.policy.drift d}

theorem same (F : Family p) (X : DriverVector p) (d : GInput p) (x : Run p)
    (hd : (paper p F X).accepts d) :
    (paper p F X).feasible d x ↔ (submittedRun p F X).feasible d x := by
  have r := reflected F X d x hd.2.2.1
  constructor
  · intro h
    have g := r.mpr h
    refine ⟨g,causal hd.2.1 g.2.2.1 g.1 ?_⟩
    filter_upwards [g.2.2.2.2.2.2] with w hw
    exact hw.2.2.2.1
  · exact fun h => r.mp h.1
end FullNoise

theorem effective (p : GParam) (F : FullNoise.Family p) (X : FullNoise.DriverVector p) :
    PlanGraph.Equivalent (FullNoise.paper p F X) (FullNoise.submittedRun p F X) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d hd x h => ⟨x,(FullNoise.same F X d x hd).mp h,rfl,tail (period d x)⟩
  · exact fun d hd x h => ⟨x,(FullNoise.same F X d x hd).mpr h,rfl,(tail (period d x)).symm⟩
end
#print axioms projectedCase
#print axioms FullNoise.causal
#print axioms FullNoise.restoreNoise
#print axioms FullNoise.reflected
#print axioms FullNoise.same
#print axioms Regulator.extend
#print axioms Regulator.boundary
#print axioms Regulator.tail
#print axioms Regulator.reflected
#print axioms effective

#check projectedCase
#check FullNoise.causal
#check FullNoise.restoreNoise
#check FullNoise.reflected
#check FullNoise.same
#check Regulator.extend
#check Regulator.boundary
#check Regulator.tail
#check Regulator.reflected
#check effective
