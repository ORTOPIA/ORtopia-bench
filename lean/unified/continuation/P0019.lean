import Submission
import WholeReference
import PlanGraph
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.PushNeg
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

set_option linter.unusedVariables false
set_option maxHeartbeats 8000000

noncomputable section

namespace PoissonWitness

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology Classical

abbrev Space := ℕ → ℝ

def density (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-x))

def D : Measure ℝ := (volume.restrict (Ioi 0)).withDensity density

lemma density_meas : Measurable density := by
  unfold density
  exact measurable_id.neg.exp.ennreal_ofReal

lemma exp_int (a : ℝ) :
    IntegrableOn (fun x : ℝ => Real.exp (-x)) (Ioi a) := by
  by_contra h
  have hzero : (∫ x : ℝ in Ioi a, Real.exp (-x)) = 0 := integral_undef h
  rw [integral_exp_neg_Ioi] at hzero
  exact (Real.exp_pos (-a)).ne' hzero

lemma exp_integral (a : ℝ) :
    (∫ x : ℝ in Ioi a, Real.exp (-x)) = Real.exp (-a) :=
  integral_exp_neg_Ioi a

lemma density_integral (a : ℝ) :
    (∫⁻ x in Ioi a, density x) = ENNReal.ofReal (Real.exp (-a)) := by
  unfold density
  rw [← ofReal_integral_eq_lintegral_ofReal (exp_int a)
    (eventually_of_forall (fun x => (Real.exp_pos (-x)).le))]
  rw [exp_integral]

lemma D_tail (a : ℝ) (ha : 0 ≤ a) :
    D (Ioi a) = ENNReal.ofReal (Real.exp (-a)) := by
  unfold D
  rw [withDensity_apply _ measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
  rw [inter_eq_left.mpr (Ioi_subset_Ioi ha)]
  exact density_integral a

local instance D_prob : IsProbabilityMeasure D := by
  constructor
  unfold D
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [density_integral]
  simp

lemma D_positive : ∀ᵐ x ∂D, 0 < x := by
  have h : D (Ioi 0) = 1 := by
    rw [D_tail 0 le_rfl]
    simp
  have h' : D (Ioi 0)ᶜ = 0 := by
    rw [measure_compl measurableSet_Ioi (measure_ne_top D _), measure_univ, h, tsub_self]
  exact ae_iff.mpr h'

def join (x : ℝ) (w : Space) : Space
  | 0 => x
  | n+1 => w n

def consMap (z : ℝ × Space) : Space := join z.1 z.2

lemma cons_meas : Measurable consMap := by
  apply measurable_pi_lambda
  intro i
  cases i with
  | zero => exact measurable_fst
  | succ i => exact (measurable_pi_apply i).comp measurable_snd

def cut (s : Set Space) (x : ℝ) : Set Space := {w | join x w ∈ s}

lemma cut_meas {s : Set Space} (hs : MeasurableSet s) (x : ℝ) :
    MeasurableSet (cut s x) := by
  have h : Measurable (fun w : Space => (x,w)) :=
    measurable_const.prod_mk measurable_id
  exact h (cons_meas hs)

def stage : ℕ → Measure Space
  | 0 => Measure.dirac (fun _ => 0)
  | n+1 => Measure.map consMap (D.prod (stage n))

local instance stage_prob (n : ℕ) : IsProbabilityMeasure (stage n) := by
  induction n with
  | zero =>
    rw [stage]
    infer_instance
  | succ n ih =>
    letI : IsProbabilityMeasure (stage n) := ih
    constructor
    rw [stage, Measure.map_apply cons_meas MeasurableSet.univ, preimage_univ,
      measure_univ]

lemma stage_step (n : ℕ) {s : Set Space} (hs : MeasurableSet s) :
    stage (n+1) s = ∫⁻ x, stage n (cut s x) ∂D := by
  rw [stage, Measure.map_apply cons_meas hs]
  exact Measure.prod_apply (cons_meas hs)

lemma section_meas (μ : Measure Space) [IsProbabilityMeasure μ]
    {s : Set Space} (hs : MeasurableSet s) :
    Measurable (fun x => μ (cut s x)) := by
  change Measurable (fun x : ℝ => μ (Prod.mk x ⁻¹' (consMap ⁻¹' s)))
  first
  | exact measurable_measure_prodMk_left (cons_meas hs)
  | exact Measure.measurable_measure_prodMk_left (cons_meas hs)
  | exact measurable_measure_prod_mk_left (cons_meas hs)
  | exact Measure.measurable_measure_prod_mk_left (cons_meas hs)
  | let f : ℝ × Space → ℝ≥0∞ :=
      (consMap ⁻¹' s).indicator (fun _ => 1)
    have hf : Measurable f := measurable_const.indicator (cons_meas hs)
    have he : (fun x : ℝ => μ (Prod.mk x ⁻¹' (consMap ⁻¹' s))) =
        fun x : ℝ => ∫⁻ w, f (x,w) ∂μ := by
      funext x
      have e : (fun w => f (x,w)) =
          (Prod.mk x ⁻¹' (consMap ⁻¹' s)).indicator (fun _ => (1 : ℝ≥0∞)) := by
        funext w
        simp only [f, indicator, mem_preimage]
      rw [e, lintegral_indicator (cut_meas hs x)]
      simp
    rw [he]
    first
    | exact hf.lintegral_prod_right
    | exact hf.lintegral_prod_right'
    | exact hf.lintegral_prod_left

def Dep (n : ℕ) (s : Set Space) : Prop :=
  ∀ w v : Space, (∀ i : ℕ, i < n → w i = v i) → (w ∈ s ↔ v ∈ s)

def Cyl (s : Set Space) : Prop := MeasurableSet s ∧ ∃ n, Dep n s

lemma dep_up {n m : ℕ} {s : Set Space} (h : Dep n s) (hn : n ≤ m) :
    Dep m s := by
  intro w v e
  exact h w v (fun i hi => e i (lt_of_lt_of_le hi hn))

lemma dep_cut {n : ℕ} {s : Set Space} (h : Dep (n+1) s) (x : ℝ) :
    Dep n (cut s x) := by
  intro w v e
  apply h (join x w) (join x v)
  intro i hi
  cases i with
  | zero => rfl
  | succ i => exact e i (Nat.lt_of_succ_lt_succ hi)

lemma dep_zero {s : Set Space} (h : Dep 0 s) : s = ∅ ∨ s = univ := by
  by_cases he : s.Nonempty
  · obtain ⟨w,hw⟩ := he
    right
    exact eq_univ_of_forall (fun v => (h w v (fun i hi => False.elim
      (Nat.not_lt_zero i hi))).mp hw)
  · left
    exact Set.not_nonempty_iff_eq_empty.mp he

lemma cyl_empty : Cyl ∅ :=
  ⟨MeasurableSet.empty,0,fun _ _ _ => Iff.rfl⟩

lemma cyl_univ : Cyl univ :=
  ⟨MeasurableSet.univ,0,fun _ _ _ => Iff.rfl⟩

lemma cyl_cut {s : Set Space} (h : Cyl s) (x : ℝ) : Cyl (cut s x) := by
  obtain ⟨n,hn⟩ := h.2
  exact ⟨cut_meas h.1 x,n,dep_cut (dep_up hn (Nat.le_succ n)) x⟩

lemma cyl_inter {s t : Set Space} (hs : Cyl s) (ht : Cyl t) :
    Cyl (s ∩ t) := by
  obtain ⟨n,hn⟩ := hs.2
  obtain ⟨m,hm⟩ := ht.2
  refine ⟨hs.1.inter ht.1,max n m,?_⟩
  intro w v e
  exact and_congr (dep_up hn (le_max_left n m) w v e)
    (dep_up hm (le_max_right n m) w v e)

lemma cyl_diff {s t : Set Space} (hs : Cyl s) (ht : Cyl t) :
    Cyl (s \ t) := by
  obtain ⟨n,hn⟩ := hs.2
  obtain ⟨m,hm⟩ := ht.2
  refine ⟨hs.1.diff ht.1,max n m,?_⟩
  intro w v e
  exact and_congr (dep_up hn (le_max_left n m) w v e)
    (not_congr (dep_up hm (le_max_right n m) w v e))

lemma stage_stable (n : ℕ) {s : Set Space} (hs : MeasurableSet s)
    (hd : Dep n s) (k : ℕ) (hk : n ≤ k) :
    stage k s = stage n s := by
  induction n generalizing s k with
  | zero =>
    rcases dep_zero hd with rfl | rfl
    · rw [measure_empty,measure_empty]
    · rw [measure_univ,measure_univ]
  | succ n ih =>
    cases k with
    | zero => exact False.elim (Nat.not_succ_le_zero n hk)
    | succ k =>
      rw [stage_step k hs,stage_step n hs]
      apply lintegral_congr_ae
      exact eventually_of_forall fun x =>
        ih (cut_meas hs x) (dep_cut hd x) k (Nat.le_of_succ_le_succ hk)

def cost (s : Set Space) : ℝ≥0∞ :=
  if h : Cyl s then stage (Classical.choose h.2) s else ⊤

lemma cost_at {n : ℕ} {s : Set Space} (hs : MeasurableSet s)
    (hd : Dep n s) : cost s = stage n s := by
  have hc : Cyl s := ⟨hs,n,hd⟩
  rw [cost,dif_pos hc]
  let k := Classical.choose hc.2
  have hk : Dep k s := Classical.choose_spec hc.2
  exact (stage_stable k hs hk (max k n) (le_max_left _ _)).symm.trans
    (stage_stable n hs hd (max k n) (le_max_right _ _))

lemma cost_empty : cost ∅ = 0 := by
  rw [cost_at MeasurableSet.empty (show Dep 0 ∅ from fun _ _ _ => Iff.rfl),
    measure_empty]

lemma cost_univ : cost univ = 1 := by
  rw [cost_at MeasurableSet.univ (show Dep 0 univ from fun _ _ _ => Iff.rfl),
    measure_univ]

lemma cost_mono {s t : Set Space} (hs : Cyl s) (ht : Cyl t) (hst : s ⊆ t) :
    cost s ≤ cost t := by
  obtain ⟨n,hn⟩ := hs.2
  obtain ⟨m,hm⟩ := ht.2
  rw [cost_at hs.1 (dep_up hn (le_max_left n m)),
    cost_at ht.1 (dep_up hm (le_max_right n m))]
  exact measure_mono hst

lemma cost_step {s : Set Space} (hs : Cyl s) :
    cost s = ∫⁻ x, cost (cut s x) ∂D := by
  obtain ⟨n,hn⟩ := hs.2
  have hd := dep_up hn (Nat.le_succ n)
  rw [cost_at hs.1 hd,stage_step n hs.1]
  apply lintegral_congr_ae
  exact eventually_of_forall fun x =>
    (cost_at (cut_meas hs.1 x) (dep_cut hd x)).symm

lemma cost_section_meas {s : Set Space} (hs : Cyl s) :
    Measurable (fun x => cost (cut s x)) := by
  obtain ⟨n,hn⟩ := hs.2
  have hd := dep_up hn (Nat.le_succ n)
  have e : (fun x => cost (cut s x)) = fun x => stage n (cut s x) := by
    funext x
    exact cost_at (cut_meas hs.1 x) (dep_cut hd x)
  rw [e]
  exact section_meas (stage n) hs.1

structure Deficit where
  s : Set Space
  f : ℕ → Set Space
  hs : Cyl s
  hf : ∀ i, Cyl (f i)
  bad : (∑' i, cost (f i)) < cost s

lemma Deficit.exists_next (b : Deficit) :
    ∃ x : ℝ, (∑' i, cost (cut (b.f i) x)) < cost (cut b.s x) := by
  by_contra hn
  have h : ∀ x : ℝ, cost (cut b.s x) ≤ ∑' i, cost (cut (b.f i) x) := by
    intro x
    exact le_of_not_gt (fun he => hn ⟨x,he⟩)
  apply (not_le_of_gt b.bad)
  calc
    cost b.s = ∫⁻ x, cost (cut b.s x) ∂D := cost_step b.hs
    _ ≤ ∫⁻ x, ∑' i, cost (cut (b.f i) x) ∂D := lintegral_mono h
    _ = ∑' i, ∫⁻ x, cost (cut (b.f i) x) ∂D := by
      apply lintegral_tsum
      intro i
      first
      | exact (cost_section_meas (b.hf i)).aemeasurable
      | exact cost_section_meas (b.hf i)
    _ = ∑' i, cost (b.f i) := tsum_congr fun i => (cost_step (b.hf i)).symm

def Deficit.pick (b : Deficit) : ℝ := Classical.choose b.exists_next

def Deficit.next (b : Deficit) : Deficit where
  s := cut b.s b.pick
  f := fun i => cut (b.f i) b.pick
  hs := cyl_cut b.hs b.pick
  hf := fun i => cyl_cut (b.hf i) b.pick
  bad := Classical.choose_spec b.exists_next

def orbit : ℕ → Deficit → Deficit
  | 0,b => b
  | n+1,b => orbit n b.next

def Deficit.path (b : Deficit) : Space := fun n => (orbit n b).pick

lemma Deficit.path_eq (b : Deficit) :
    b.path = join b.pick b.next.path := by
  funext n
  cases n <;> rfl

lemma Deficit.avoids (n : ℕ) (b : Deficit) (i : ℕ)
    (hd : Dep n (b.s \ b.f i)) : b.path ∈ b.s \ b.f i := by
  induction n generalizing b with
  | zero =>
    have hn : ¬ b.s ⊆ b.f i := by
      intro h
      have he : cost (b.f i) ≤ ∑' j, cost (b.f j) := by
        exact ENNReal.le_tsum (f := fun j => cost (b.f j)) i
      exact (not_le_of_gt b.bad) ((cost_mono b.hs (b.hf i) h).trans he)
    by_contra hp
    apply hn
    intro w hw
    by_contra hnw
    exact hp ((hd w b.path (fun j hj => False.elim
      (Nat.not_lt_zero j hj))).mp ⟨hw,hnw⟩)
  | succ n ih =>
    have he : Dep n (b.next.s \ b.next.f i) := dep_cut hd b.pick
    rw [b.path_eq]
    exact ih b.next he

lemma cost_cover {s : Set Space} (hs : Cyl s) (f : ℕ → Set Space)
    (hcov : s ⊆ ⋃ i, f i) : cost s ≤ ∑' i, cost (f i) := by
  by_cases hf : ∀ i, Cyl (f i)
  · by_contra hn
    let b : Deficit := ⟨s,f,hs,hf,lt_of_not_ge hn⟩
    have havoid (i : ℕ) : b.path ∈ s \ f i := by
      obtain ⟨n,hn⟩ := (cyl_diff hs (hf i)).2
      exact Deficit.avoids n b i hn
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcov (havoid 0).1)
    exact (havoid i).2 hi
  · obtain ⟨i,hi⟩ := not_forall.mp hf
    have he : cost (f i) ≤ ∑' j, cost (f j) := by
      exact ENNReal.le_tsum (f := fun j => cost (f j)) i
    rw [cost,dif_neg hi] at he
    exact le_trans le_top he

def outer : OuterMeasure Space := OuterMeasure.ofFunction cost cost_empty

lemma outer_le (s : Set Space) : outer s ≤ cost s := by
  first
  | exact OuterMeasure.ofFunction_le cost cost_empty s
  | exact OuterMeasure.ofFunction_le _ _ _
  | change (⨅ (f : ℕ → Set Space) (_ : s ⊆ ⋃ i, f i),
        ∑' i, cost (f i)) ≤ cost s
    let f : ℕ → Set Space := fun i => if i = 0 then s else ∅
    have hs : s ⊆ ⋃ i, f i := by
      intro w hw
      exact mem_iUnion.mpr ⟨0,by simpa [f] using hw⟩
    apply iInf_le_of_le f
    apply iInf_le_of_le hs
    rw [tsum_eq_single 0]
    · simp [f]
    · intro i hi
      simp [f,hi,cost_empty]

lemma outer_cyl {s : Set Space} (hs : Cyl s) : outer s = cost s := by
  apply le_antisymm (outer_le s)
  change cost s ≤ ⨅ (f : ℕ → Set Space) (_ : s ⊆ ⋃ i, f i),
    ∑' i, cost (f i)
  exact le_iInf fun f => le_iInf fun h => cost_cover hs f h

lemma cost_split {s : Set Space} (hs : Cyl s) (t : Set Space) :
    cost (t ∩ s) + cost (t \ s) ≤ cost t := by
  by_cases ht : Cyl t
  · obtain ⟨n,hn⟩ := ht.2
    obtain ⟨m,hm⟩ := hs.2
    let k := max n m
    have h₁ : Dep k t := dep_up hn (le_max_left n m)
    have h₂ : Dep k s := dep_up hm (le_max_right n m)
    have hi : Dep k (t ∩ s) := fun w v e =>
      and_congr (h₁ w v e) (h₂ w v e)
    have hd : Dep k (t \ s) := fun w v e =>
      and_congr (h₁ w v e) (not_congr (h₂ w v e))
    have he : (t ∩ s) ∪ (t \ s) = t := by
      ext w
      simp only [mem_union,mem_inter_iff,mem_diff]
      tauto
    have hj : Disjoint (t ∩ s) (t \ s) :=
      disjoint_left.mpr fun _ ha hb => hb.2 ha.2
    rw [cost_at (ht.1.inter hs.1) hi,cost_at (ht.1.diff hs.1) hd,
      cost_at ht.1 h₁,← measure_union hj (ht.1.diff hs.1),he]
  · rw [show cost t = ⊤ by rw [cost,dif_neg ht]]
    exact le_top

lemma outer_split {s : Set Space} (hs : Cyl s) (t : Set Space) :
    outer t = outer (t ∩ s) + outer (t \ s) := by
  apply le_antisymm
  · have he : t ⊆ (t ∩ s) ∪ (t \ s) := by
      intro w hw
      by_cases h : w ∈ s
      · exact Or.inl ⟨hw,h⟩
      · exact Or.inr ⟨hw,h⟩
    exact (measure_mono he).trans (measure_union_le _ _)
  · change outer (t ∩ s) + outer (t \ s) ≤
      ⨅ (f : ℕ → Set Space) (_ : t ⊆ ⋃ i, f i), ∑' i, cost (f i)
    apply le_iInf
    intro f
    apply le_iInf
    intro hf
    have hi : t ∩ s ⊆ ⋃ i, f i ∩ s := by
      intro w hw
      obtain ⟨i,hi⟩ := mem_iUnion.mp (hf hw.1)
      exact mem_iUnion.mpr ⟨i,hi,hw.2⟩
    have hd : t \ s ⊆ ⋃ i, f i \ s := by
      intro w hw
      obtain ⟨i,hi⟩ := mem_iUnion.mp (hf hw.1)
      exact mem_iUnion.mpr ⟨i,hi,hw.2⟩
    have h₁ : outer (t ∩ s) ≤ ∑' i, cost (f i ∩ s) := by
      apply le_trans (measure_mono hi)
      exact (measure_iUnion_le _).trans
        (ENNReal.tsum_le_tsum fun i => outer_le (f i ∩ s))
    have h₂ : outer (t \ s) ≤ ∑' i, cost (f i \ s) := by
      apply le_trans (measure_mono hd)
      exact (measure_iUnion_le _).trans
        (ENNReal.tsum_le_tsum fun i => outer_le (f i \ s))
    apply le_trans (add_le_add h₁ h₂)
    rw [← ENNReal.tsum_add]
    exact ENNReal.tsum_le_tsum fun i => cost_split hs (f i)

def cylinders : Set (Set Space) := {s | Cyl s}

lemma cylinders_pi : IsPiSystem cylinders := by
  intro s hs t ht hne
  exact cyl_inter hs ht

lemma cylinders_generate :
    (inferInstance : MeasurableSpace Space) =
      MeasurableSpace.generateFrom cylinders := by
  apply le_antisymm
  · unfold Space MeasurableSpace.pi
    apply iSup_le
    intro i s hs
    obtain ⟨t,ht,rfl⟩ := hs
    apply MeasurableSpace.measurableSet_generateFrom
    change Cyl {w : Space | w i ∈ t}
    refine ⟨(measurable_pi_apply i) ht,i+1,?_⟩
    intro w v e
    change w i ∈ t ↔ v i ∈ t
    rw [e i (Nat.lt_succ_self i)]
  · apply MeasurableSpace.generateFrom_le
    intro s hs
    exact (show Cyl s from hs).1

lemma outer_meas :
    (inferInstance : MeasurableSpace Space) ≤ outer.caratheodory := by
  rw [cylinders_generate]
  apply MeasurableSpace.generateFrom_le
  intro s hs
  first
  | exact outer_split hs
  | intro t
    exact outer_split hs t
  | intro t
    exact le_of_eq (outer_split hs t).symm

def P : Measure Space := outer.toMeasure outer_meas

lemma P_cyl {s : Set Space} (hs : Cyl s) : P s = cost s := by
  exact (toMeasure_apply outer outer_meas hs.1).trans (outer_cyl hs)

local instance P_prob : IsProbabilityMeasure P := by
  constructor
  exact (P_cyl cyl_univ).trans cost_univ

lemma cons_law : Measure.map consMap (D.prod P) = P := by
  have hbox : ∀ s ∈ cylinders, (Measure.map consMap (D.prod P)) s = P s := by
    intro s hs
    have hc : Cyl s := hs
    rw [Measure.map_apply cons_meas hc.1,Measure.prod_apply (cons_meas hc.1),
      P_cyl hc,cost_step hc]
    apply lintegral_congr_ae
    exact eventually_of_forall fun x => P_cyl (cyl_cut hc x)
  have hu : (Measure.map consMap (D.prod P)) univ = P univ := by
    rw [Measure.map_apply cons_meas MeasurableSet.univ,preimage_univ,
      measure_univ,measure_univ]
  letI : IsProbabilityMeasure (Measure.map consMap (D.prod P)) :=
    ⟨hu.trans measure_univ⟩
  exact Measure.ext_of_generateFrom_of_iUnion cylinders (fun _ => univ)
    cylinders_generate cylinders_pi (eq_univ_of_forall fun _ => mem_iUnion.mpr ⟨0,mem_univ _⟩) (fun _ => cyl_univ)
    (fun _ => measure_ne_top _ _) hbox

lemma split_prob (s : Set Space) (hs : MeasurableSet s) :
    P s = ∫⁻ x, P {w | join x w ∈ s} ∂D := by
  calc
    P s = (D.prod P) (consMap ⁻¹' s) := by
      rw [← Measure.map_apply cons_meas hs,cons_law]
    _ = _ := Measure.prod_apply (cons_meas hs)

def shift (w : Space) : Space := fun i => w (i+1)

lemma shift_meas : Measurable shift :=
  measurable_pi_lambda _ (fun i => measurable_pi_apply (i+1))

lemma first_tail (s : Set ℝ) (t : Set Space) (hs : MeasurableSet s)
    (ht : MeasurableSet t) :
    P {w | w 0 ∈ s ∧ shift w ∈ t} = D s * P t := by
  let A : Set Space := {w | w 0 ∈ s ∧ shift w ∈ t}
  have hA : MeasurableSet A := ((measurable_pi_apply 0) hs).inter (shift_meas ht)
  have e : consMap ⁻¹' A = s ×ˢ t := by
    ext z
    rfl
  change P A = _
  calc
    P A = (D.prod P) (consMap ⁻¹' A) := by
      rw [← Measure.map_apply cons_meas hA,cons_law]
    _ = _ := by rw [e,Measure.prod_prod]

lemma shift_prob (s : Set Space) (hs : MeasurableSet s) :
    P (shift ⁻¹' s) = P s := by
  have e : shift ⁻¹' s = {w : Space | w 0 ∈ univ ∧ shift w ∈ s} := by
    ext w
    simp
  rw [e,first_tail _ _ MeasurableSet.univ hs,measure_univ,one_mul]

lemma first_prob (s : Set ℝ) (hs : MeasurableSet s) :
    P {w | w 0 ∈ s} = D s := by
  simpa only [mem_univ,and_true,measure_univ,mul_one] using
    first_tail s univ hs MeasurableSet.univ

lemma coord_pos (n : ℕ) : ∀ᵐ w ∂P, 0 < w n := by
  induction n with
  | zero =>
    apply ae_iff.mpr
    change P {w | w 0 ∈ (Ioi 0)ᶜ} = 0
    rw [first_prob _ measurableSet_Ioi.compl]
    exact ae_iff.mp D_positive
  | succ n ih =>
    apply ae_iff.mpr
    change P (shift ⁻¹' {w | ¬ 0 < w n}) = 0
    have hm : MeasurableSet {w : Space | ¬ 0 < w n} :=
      (measurableSet_lt (measurable_const (a := (0:ℝ))) (measurable_pi_apply n)).compl
    rw [shift_prob _ hm]
    exact ae_iff.mp ih

def small (n : ℕ) : Set Space := {w | ∀ k : ℕ, w (n+k) ≤ 1}

lemma small_meas (n : ℕ) : MeasurableSet (small n) := by
  simp only [small,setOf_forall]
  exact MeasurableSet.iInter fun k =>
    measurableSet_le (measurable_pi_apply (n+k)) measurable_const

lemma small_zero : P (small 0) = 0 := by
  have e : small 0 = {w | w 0 ∈ Iic 1 ∧ shift w ∈ small 0} := by
    ext w
    simp only [small,mem_setOf_eq,Nat.zero_add,mem_Iic,shift]
    constructor
    · exact fun h => ⟨h 0,fun k => h (k+1)⟩
    · rintro ⟨h,k⟩ i
      cases i with
      | zero => exact h
      | succ i => exact k i
  have hp : P (small 0) = D (Iic 1) * P (small 0) := by
    exact (congrArg P e).trans (first_tail _ _ measurableSet_Iic (small_meas 0))
  have hd : D (Iic 1) + D (Ioi 1) = 1 := by
    have hj : Disjoint (Iic (1 : ℝ)) (Ioi 1) :=
      disjoint_left.mpr fun _ hx hy => (not_lt_of_ge (mem_Iic.mp hx)) (mem_Ioi.mp hy)
    rw [← measure_union hj measurableSet_Ioi,Iic_union_Ioi,measure_univ]
  have hreal := congrArg ENNReal.toReal hd
  rw [ENNReal.toReal_add (measure_ne_top D _) (measure_ne_top D _),
    D_tail 1 (by norm_num),ENNReal.toReal_ofReal (Real.exp_pos _).le] at hreal
  norm_num at hreal
  have hlt : (D (Iic 1)).toReal < 1 := by
    linarith [Real.exp_pos (-1)]
  have he := congrArg ENNReal.toReal hp
  rw [ENNReal.toReal_mul] at he
  have hz : (P (small 0)).toReal = 0 := by
    by_contra hn
    have hpos := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hn)
    nlinarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top P (small 0)),hz,ENNReal.ofReal_zero]

lemma small_null (n : ℕ) : P (small n) = 0 := by
  induction n with
  | zero => exact small_zero
  | succ n ih =>
    have e : small (n+1) = shift ⁻¹' small n := by
      ext w
      simp only [small,mem_setOf_eq,mem_preimage,shift]
      constructor
      · intro h k
        simpa only [Nat.add_assoc,Nat.add_comm 1 k] using h k
      · intro h k
        simpa only [Nat.add_assoc,Nat.add_comm 1 k] using h k
    rw [e,shift_prob _ (small_meas n),ih]

def good : Set Space :=
  {w | (∀ i, 0 < w i) ∧ ∀ n, ∃ k : ℕ, 1 < w (n+k)}

lemma good_meas : MeasurableSet good := by
  have h : good = (⋂ i : ℕ, {w : Space | 0 < w i}) ∩
      ⋂ n : ℕ, (small n)ᶜ := by
    ext w
    simp [good,small,not_forall]
  rw [h]
  exact (MeasurableSet.iInter fun i =>
    measurableSet_lt measurable_const (measurable_pi_apply i)).inter
    (MeasurableSet.iInter fun n => (small_meas n).compl)

lemma good_ae : ∀ᵐ w ∂P, w ∈ good := by
  have h : ∀ᵐ w ∂P, ∀ n, w ∉ small n :=
    ae_all_iff.mpr fun n => ae_iff.mpr (by
      simpa only [not_not,setOf_mem_eq] using small_null n)
  filter_upwards [ae_all_iff.mpr coord_pos,h] with w hw hw'
  refine ⟨hw,?_⟩
  intro n
  by_contra hn
  exact hw' n (fun k => le_of_not_gt (fun hk => hn ⟨k,hk⟩))

lemma join_good {w : Space} {x : ℝ} (hx : 0 < x) (hw : w ∈ good) :
    join x w ∈ good := by
  constructor
  · intro i
    cases i with
    | zero => exact hx
    | succ i => exact hw.1 i
  · intro n
    obtain ⟨k,hk⟩ := hw.2 n
    refine ⟨k+1,?_⟩
    rw [← Nat.add_assoc]
    exact hk

def gap (w : Space) (i : ℕ) : ℝ := if w ∈ good then w i else 2

lemma gap_meas (i : ℕ) : Measurable (fun w => gap w i) :=
  Measurable.ite good_meas (measurable_pi_apply i) measurable_const

lemma gap_pos (w : Space) (i : ℕ) : 0 < gap w i := by
  unfold gap
  split_ifs with h
  · exact h.1 i
  · norm_num

lemma gap_large (w : Space) (n : ℕ) : ∃ k : ℕ, 1 < gap w (n+k) := by
  by_cases h : w ∈ good
  · obtain ⟨k,hk⟩ := h.2 n
    exact ⟨k,by simpa only [gap,if_pos h] using hk⟩
  · exact ⟨0,by norm_num [gap,h]⟩

def stamp (w : Space) : ℕ → ℝ
  | 0 => 0
  | n+1 => stamp w n + gap w n

lemma stamp_meas (n : ℕ) : Measurable (fun w => stamp w n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact ih.add (gap_meas n)

lemma stamp_strict (w : Space) : StrictMono (stamp w) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [stamp]
  exact lt_add_of_pos_right _ (gap_pos w n)

lemma stamp_nonneg (w : Space) (n : ℕ) : 0 ≤ stamp w n :=
  (stamp_strict w).monotone (Nat.zero_le n)

lemma stamp_unbounded (w : Space) (t : ℝ) :
    ∃ n : ℕ, t < stamp w (n+1) := by
  have h : ∀ m : ℕ, ∃ n : ℕ, (m : ℝ) ≤ stamp w n := by
    intro m
    induction m with
    | zero => exact ⟨0,by simp [stamp]⟩
    | succ m ih =>
      obtain ⟨n,hn⟩ := ih
      obtain ⟨k,hk⟩ := gap_large w n
      have he := (stamp_strict w).monotone (Nat.le_add_right n k)
      refine ⟨n+k+1,?_⟩
      rw [stamp,Nat.cast_succ]
      linarith
  obtain ⟨m,hm⟩ := exists_nat_gt t
  obtain ⟨n,hn⟩ := h m
  exact ⟨n,lt_of_lt_of_le hm (hn.trans ((stamp_strict w).monotone (Nat.le_succ n)))⟩

def count (w : Space) (t : ℝ) : ℕ := Nat.find (stamp_unbounded w t)

lemma count_upper (w : Space) (t : ℝ) : t < stamp w (count w t + 1) :=
  Nat.find_spec (stamp_unbounded w t)

lemma count_lower (w : Space) {t : ℝ} (ht : 0 ≤ t) :
    stamp w (count w t) ≤ t := by
  cases h : count w t with
  | zero => exact ht
  | succ n =>
    by_contra hn
    have e : count w t ≤ n := Nat.find_min' (stamp_unbounded w t) (lt_of_not_ge hn)
    rw [h] at e
    exact Nat.not_succ_le_self n e

lemma count_iff (w : Space) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    count w t = n ↔ stamp w n ≤ t ∧ t < stamp w (n+1) := by
  constructor
  · intro h
    subst n
    exact ⟨count_lower w ht,count_upper w t⟩
  · rintro ⟨hl,hu⟩
    apply le_antisymm
    · exact Nat.find_min' (stamp_unbounded w t) hu
    · by_contra hn
      have hle : count w t + 1 ≤ n := Nat.succ_le_of_lt (lt_of_not_ge hn)
      exact (not_lt_of_ge (((stamp_strict w).monotone hle).trans hl)) (count_upper w t)

lemma count_zero (w : Space) : count w 0 = 0 := by
  apply (count_iff w le_rfl 0).mpr
  exact ⟨le_rfl,by simpa only [stamp,zero_add] using gap_pos w 0⟩

lemma count_zero_iff (w : Space) {t : ℝ} (ht : 0 ≤ t) :
    count w t = 0 ↔ t < gap w 0 := by
  rw [count_iff w ht]
  simp only [stamp,zero_add,ht,true_and]

lemma count_mono (w : Space) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    count w a ≤ count w b := by
  exact Nat.find_min' (stamp_unbounded w a) (lt_of_le_of_lt hab (count_upper w b))

lemma count_right (w : Space) (t : ℝ) (ht : 0 ≤ t) :
    ∃ h : ℝ, 0 < h ∧ ∀ u, t ≤ u → u < t+h → count w u = count w t := by
  refine ⟨stamp w (count w t + 1) - t,sub_pos.mpr (count_upper w t),?_⟩
  intro u hu hu'
  apply (count_iff w (ht.trans hu) _).mpr
  exact ⟨(count_lower w ht).trans hu,by linarith⟩

lemma count_onto (w : Space) (m : ℕ) :
    ∃ t : ℝ, 0 ≤ t ∧ count w t = m := by
  refine ⟨stamp w m,stamp_nonneg w m,?_⟩
  exact (count_iff w (stamp_nonneg w m) m).mpr
    ⟨le_rfl,stamp_strict w (Nat.lt_succ_self m)⟩

lemma count_meas (t : ℝ) : Measurable (fun w => count w t) := by
  by_cases ht : 0 ≤ t
  · have h : ∀ n, MeasurableSet {w | count w t = n} := by
      intro n
      have e : {w | count w t = n} =
          {w | stamp w n ≤ t} ∩ {w | t < stamp w (n+1)} := by
        ext w
        exact count_iff w ht n
      rw [e]
      exact (measurableSet_le (stamp_meas n) measurable_const).inter
        (measurableSet_lt measurable_const (stamp_meas (n+1)))
    intro s hs
    have e : (fun w => count w t) ⁻¹' s = ⋃ n ∈ s, {w | count w t = n} := by
      ext w
      simp
    rw [e]
    exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => h n
  · have e : (fun w => count w t) = fun _ : Space => 0 := by
      funext w
      apply Nat.eq_zero_of_le_zero
      exact Nat.find_min' (stamp_unbounded w t)
        (lt_of_lt_of_le (lt_of_not_ge ht) (stamp_nonneg w 1))
    rw [e]
    exact measurable_const

lemma process_meas : Measurable count :=
  measurable_pi_lambda _ count_meas

lemma stamp_join {w : Space} {x : ℝ} (hx : 0 < x) (hw : w ∈ good) (n : ℕ) :
    stamp (join x w) (n+1) = x + stamp w n := by
  induction n with
  | zero => simp only [stamp,gap,if_pos (join_good hx hw),join,zero_add,add_zero]
  | succ n ih =>
    rw [stamp,ih,stamp,add_assoc]
    simp only [gap,if_pos (join_good hx hw),if_pos hw,join]

lemma count_join {w : Space} {x t : ℝ} (hx : 0 < x) (hw : w ∈ good) (ht : x ≤ t) :
    count (join x w) t = count w (t-x) + 1 := by
  apply (count_iff _ (hx.le.trans ht) _).mpr
  rw [stamp_join hx hw,stamp_join hx hw]
  exact ⟨by linarith [count_lower w (sub_nonneg.mpr ht)],
    by linarith [count_upper w (t-x)]⟩

lemma count_join_zero {w : Space} {x t : ℝ} (hx : 0 < x) (hw : w ∈ good)
    (ht : 0 ≤ t) : count (join x w) t = 0 ↔ t < x := by
  rw [count_zero_iff _ ht]
  simp only [gap,if_pos (join_good hx hw),join]


def q (a b : ℝ) (m : ℕ) : ℝ :=
  Real.exp (-b) * (b-a)^m / (m.factorial : ℝ)

lemma q_nonneg {a b : ℝ} (h : a ≤ b) (m : ℕ) : 0 ≤ q a b m := by
  unfold q
  have h' := sub_nonneg.mpr h
  positivity

def mass {n : ℕ} (t : Fin (n+1) → ℝ) (c : Fin n → ℕ) : ℝ :=
  ∏ i : Fin n, q 0 (t i.succ - t i.castSucc) (c i)

lemma mass_nonneg {n : ℕ} {t : Fin (n+1) → ℝ} (ht : Monotone t)
    (c : Fin n → ℕ) : 0 ≤ mass t c := by
  apply Finset.prod_nonneg
  intro i hi
  apply q_nonneg
  exact sub_nonneg.mpr (ht (show i.castSucc ≤ i.succ from Nat.le_succ i.val))

def inc {n : ℕ} (b : ℝ) (t : Fin (n+1) → ℝ) (c : Fin n → ℕ) : Set Space :=
  {w | ∀ i : Fin n, count w (b + (t i.succ - t 0)) =
    count w (b + (t i.castSucc - t 0)) + c i}

def joint {n : ℕ} (a b : ℝ) (m : ℕ) (t : Fin (n+1) → ℝ)
    (c : Fin n → ℕ) : Set Space :=
  {w | count w a = 0 ∧ count w b = m ∧ w ∈ inc b t c}

lemma inc_meas {n : ℕ} (b : ℝ) (t : Fin (n+1) → ℝ) (c : Fin n → ℕ) :
    MeasurableSet (inc b t c) := by
  simp only [inc,setOf_forall]
  exact MeasurableSet.iInter fun i =>
    measurableSet_eq_fun_of_countable (count_meas _) ((count_meas _).add measurable_const)

lemma joint_meas {n : ℕ} (a b : ℝ) (m : ℕ) (t : Fin (n+1) → ℝ) (c : Fin n → ℕ) :
    MeasurableSet (joint a b m t c) :=
  (measurableSet_eq_fun_of_countable (count_meas a) measurable_const).inter
    ((measurableSet_eq_fun_of_countable (count_meas b) measurable_const).inter (inc_meas b t c))

lemma inc_join {n : ℕ} {b x : ℝ} {w : Space} (hx : 0 < x) (hw : w ∈ good)
    (hb : x ≤ b) {t : Fin (n+1) → ℝ} (ht : Monotone t) (c : Fin n → ℕ) :
    join x w ∈ inc b t c ↔ w ∈ inc (b-x) t c := by
  have h (i : Fin (n+1)) :
      count (join x w) (b + (t i - t 0)) =
        count w (b-x + (t i - t 0)) + 1 := by
    have hi : t 0 ≤ t i := ht (Fin.zero_le i)
    rw [count_join hx hw (by linarith : x ≤ b + (t i - t 0))]
    rw [show b + (t i - t 0) - x = b-x + (t i - t 0) by ring]
  simp only [inc,mem_setOf_eq,h]
  constructor
  · intro e i
    have k := e i
    omega
  · intro e i
    have k := e i
    omega

lemma section_joint {n : ℕ} {a b x : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hx : 0 < x)
    (m : ℕ) {t : Fin (n+1) → ℝ} (ht : Monotone t) (c : Fin n → ℕ) :
    P {w | join x w ∈ joint a b (m+1) t c} =
      (Ioc a b).indicator (fun z => P (joint 0 (b-z) m t c)) x := by
  by_cases h : x ∈ Ioc a b
  · rw [indicator_of_mem h]
    apply measure_congr
    filter_upwards [good_ae] with w hw
    apply propext
    change (count (join x w) a = 0 ∧ count (join x w) b = m+1 ∧
        join x w ∈ inc b t c) ↔
      (count w 0 = 0 ∧ count w (b-x) = m ∧ w ∈ inc (b-x) t c)
    rw [count_join_zero hx hw ha,count_join hx hw h.2,
      inc_join hx hw h.2 ht c,count_zero]
    constructor
    · rintro ⟨_,he,hi⟩
      exact ⟨rfl,Nat.succ.inj he,hi⟩
    · rintro ⟨_,he,hi⟩
      exact ⟨h.1,congrArg Nat.succ he,hi⟩
  · rw [indicator_of_not_mem h]
    have hn : ∀ᵐ w ∂P, ¬ join x w ∈ joint a b (m+1) t c := by
      filter_upwards [good_ae] with w hw
      rintro ⟨h1,h2,h3⟩
      have hax := (count_join_zero hx hw ha).mp h1
      have hbx : x ≤ b := by
        by_contra hn
        have he := (count_join_zero hx hw (ha.trans hab)).mpr (lt_of_not_ge hn)
        rw [he] at h2
        exact Nat.succ_ne_zero m h2.symm
      exact h ⟨hax,hbx⟩
    simpa only [not_not] using ae_iff.mp hn

lemma poly_integral {a b : ℝ} (hab : a ≤ b) (m : ℕ) (K : ℝ) :
    (∫ x in Ioc a b, Real.exp (-b) * (b-x)^m / (m.factorial : ℝ) * K) =
      q a b (m+1) * K := by
  let F : ℝ → ℝ := fun x =>
    -(Real.exp (-b) * (b-x)^(m+1) / ((m+1).factorial : ℝ) * K)
  let f : ℝ → ℝ := fun x =>
    Real.exp (-b) * (b-x)^m / (m.factorial : ℝ) * K
  have hd (x : ℝ) : HasDerivAt F (f x) x := by
    have h := ((((((hasDerivAt_id' x).const_sub b).pow (m+1)).const_mul
      (Real.exp (-b))).div_const ((m+1).factorial : ℝ)).mul_const K).neg
    have hm : (m.factorial : ℝ) ≠ 0 := by positivity
    have hm' : (m : ℝ) + 1 ≠ 0 := by positivity
    dsimp only [F,f]
    convert h using 1
    simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Nat.add_sub_cancel]
    field_simp [hm,hm']
    <;> ring
  have hc : Continuous f := by
    dsimp only [f]
    continuity
  have he : (∫ x in a..b, f x) = F b - F a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (hc.intervalIntegrable a b)
  rw [intervalIntegral.integral_of_le hab] at he
  change (∫ x in Ioc a b, f x) = _
  rw [he]
  simp only [F,q,sub_self,zero_pow (Nat.succ_ne_zero m),mul_zero,
    zero_div,zero_mul,neg_zero,zero_sub,neg_neg]

lemma step_integral {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (m : ℕ)
    {K : ℝ} (hK : 0 ≤ K) :
    (∫⁻ x, (Ioc a b).indicator
      (fun z => ENNReal.ofReal (q 0 (b-z) m * K)) x ∂D) =
      ENNReal.ofReal (q a b (m+1) * K) := by
  let g : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (q 0 (b-z) m * K)
  have hg : Measurable g := by
    dsimp only [g,q]
    apply Measurable.ennreal_ofReal
    apply Continuous.measurable
    continuity
  let f : ℝ → ℝ := fun x => Real.exp (-b) * (b-x)^m / (m.factorial : ℝ) * K
  have hcont : Continuous f := by
    dsimp only [f]
    continuity
  have hint : IntegrableOn f (Ioc a b) :=
    (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hn : 0 ≤ᵐ[volume.restrict (Ioc a b)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have he := sub_nonneg.mpr hx.2
    change 0 ≤ Real.exp (-b) * (b-x)^m / (m.factorial : ℝ) * K
    positivity
  have he (x : ℝ) :
      density x * (Ioc a b).indicator g x =
        (Ioc a b).indicator (fun y => ENNReal.ofReal (f y)) x := by
    by_cases hx : x ∈ Ioc a b
    · rw [indicator_of_mem hx,indicator_of_mem hx]
      dsimp only [density,g]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      dsimp only [q,f]
      rw [sub_zero,← mul_assoc,← mul_div_assoc,← mul_assoc,← Real.exp_add]
      rw [show -x + -(b-x) = -b by ring]
    · rw [indicator_of_not_mem hx,indicator_of_not_mem hx,mul_zero]
  change (∫⁻ x, (Ioc a b).indicator g x ∂D) = _
  unfold D
  rw [lintegral_withDensity_eq_lintegral_mul _ density_meas
      (hg.indicator measurableSet_Ioc)]
  simp only [Pi.mul_apply,he]
  rw [lintegral_indicator (fun y => ENNReal.ofReal (f y)) measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc]
  have hs : Ioc a b ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_le_of_lt ha hx.1
  rw [inter_eq_left.mpr hs,← ofReal_integral_eq_lintegral_ofReal hint hn]
  exact congrArg ENNReal.ofReal (poly_integral hab m K)

lemma joint_succ {n : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (m : ℕ) {t : Fin (n+1) → ℝ} (ht : Monotone t) (c : Fin n → ℕ)
    (ih : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      P (joint a b m t c) = ENNReal.ofReal (q a b m * mass t c)) :
    P (joint a b (m+1) t c) = ENNReal.ofReal (q a b (m+1) * mass t c) := by
  rw [split_prob _ (joint_meas a b (m+1) t c)]
  refine Eq.trans (lintegral_congr_ae ?_) (step_integral ha hab m (mass_nonneg ht c))
  filter_upwards [D_positive] with x hx
  rw [section_joint ha hab hx m ht c]
  by_cases h : x ∈ Ioc a b
  · rw [indicator_of_mem h,indicator_of_mem h]
    exact ih 0 (b-x) le_rfl (sub_nonneg.mpr h.2)
  · rw [indicator_of_not_mem h,indicator_of_not_mem h]

lemma joint_empty_zero {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (t : Fin 1 → ℝ) (c : Fin 0 → ℕ) :
    P (joint a b 0 t c) = ENNReal.ofReal (q a b 0 * mass t c) := by
  have he : P (joint a b 0 t c) = P {w | w 0 ∈ Ioi b} := by
    apply measure_congr
    filter_upwards [good_ae] with w hw
    apply propext
    change (count w a = 0 ∧ count w b = 0 ∧ w ∈ inc b t c) ↔ b < w 0
    rw [count_zero_iff w ha,count_zero_iff w (ha.trans hab)]
    simp only [gap,if_pos hw]
    constructor
    · exact fun h => h.2.1
    · intro h
      exact ⟨lt_of_le_of_lt hab h,h,fun i => Fin.elim0 i⟩
  rw [he,first_prob _ measurableSet_Ioi,D_tail b (ha.trans hab)]
  simp [q,mass]

lemma joint_zero_step {n : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {t : Fin (n+2) → ℝ} (ht : Monotone t) (c : Fin (n+1) → ℕ) :
    joint a b 0 t c =
      joint b (b + (t (Fin.succ 0) - t 0)) (c 0)
        (fun i : Fin (n+1) => t i.succ) (fun i : Fin n => c i.succ) := by
  let b' := b + (t (Fin.succ 0) - t 0)
  have et (i : Fin (n+1)) :
      b' + (t i.succ - t (Fin.succ 0)) = b + (t i.succ - t 0) := by
    dsimp only [b']
    ring
  ext w
  constructor
  · rintro ⟨hw,hb,hinc⟩
    refine ⟨hb,?_,?_⟩
    · have h0 := hinc 0
      have e0 : (Fin.castSucc (0 : Fin (n+1))) = 0 := rfl
      rw [e0,sub_self,add_zero,hb,zero_add] at h0
      exact h0
    · intro i
      change count w (b' + (t i.succ.succ - t (Fin.succ 0))) =
        count w (b' + (t i.castSucc.succ - t (Fin.succ 0))) + c i.succ
      rw [et,et]
      exact hinc i.succ
  · rintro ⟨hb,hb',hinc⟩
    have hw : count w a = 0 := by
      apply Nat.eq_zero_of_le_zero
      exact (count_mono w ha hab).trans (le_of_eq hb)
    refine ⟨hw,hb,?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change count w (b + (t (Fin.succ 0) - t 0)) =
        count w (b + (t 0 - t 0)) + c 0
      rw [sub_self,add_zero,hb,zero_add]
      exact hb'
    · have e := hinc j
      change count w (b' + (t j.succ.succ - t (Fin.succ 0))) =
        count w (b' + (t j.castSucc.succ - t (Fin.succ 0))) + c j.succ at e
      rw [et,et] at e
      exact e

lemma mass_step {n : ℕ} (t : Fin (n+2) → ℝ) (c : Fin (n+1) → ℕ) :
    mass t c = q 0 (t (Fin.succ 0) - t 0) (c 0) *
      mass (fun i : Fin (n+1) => t i.succ) (fun i : Fin n => c i.succ) := by
  unfold mass
  exact Fin.prod_univ_succ
    (fun i : Fin (n+1) => q 0 (t i.succ - t i.castSucc) (c i))

lemma joint_prob (n : ℕ) (t : Fin (n+1) → ℝ) (ht : Monotone t) (c : Fin n → ℕ)
    (m : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    P (joint a b m t c) = ENNReal.ofReal (q a b m * mass t c) := by
  induction n generalizing m a b with
  | zero =>
    induction m generalizing a b with
    | zero => exact joint_empty_zero ha hab t c
    | succ m ih => exact joint_succ ha hab m ht c ih
  | succ n ih =>
    induction m generalizing a b with
    | zero =>
      let u : Fin (n+1) → ℝ := fun i => t i.succ
      let v : Fin n → ℕ := fun i => c i.succ
      let r := t (Fin.succ 0) - t 0
      have hu : Monotone u := by
        intro i j hij
        exact ht (show i.succ ≤ j.succ from Nat.succ_le_succ hij)
      have hr : 0 ≤ r := sub_nonneg.mpr (ht (Fin.zero_le _))
      have he := ih u hu v (c 0) b (b+r) (ha.trans hab) (le_add_of_nonneg_right hr)
      rw [joint_zero_step ha hab ht c]
      change P (joint b (b+r) (c 0) u v) = _
      rw [he,mass_step]
      congr 1
      change q b (b+r) (c 0) * mass u v =
        q a b 0 * (q 0 r (c 0) * mass u v)
      simp only [q,pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one,div_one,
        add_sub_cancel_left,sub_zero]
      rw [show -(b+r) = -b + -r by ring,Real.exp_add]
      ring
    | succ m hm => exact joint_succ ha hab m ht c hm

lemma count_prob (b : ℝ) (hb : 0 ≤ b) (m : ℕ) :
    P {w | count w b = m} = ENNReal.ofReal (q 0 b m) := by
  let t : Fin 1 → ℝ := fun _ => 0
  let c : Fin 0 → ℕ := fun _ => 0
  have ht : Monotone t := fun _ _ _ => le_rfl
  have e : joint 0 b m t c = {w | count w b = m} := by
    ext w
    constructor
    · exact fun h => h.2.1
    · exact fun h => ⟨count_zero w,h,fun i => Fin.elim0 i⟩
  have h := joint_prob 0 t ht c m 0 b le_rfl hb
  rw [e] at h
  simpa only [mass,Finset.univ_eq_empty,Finset.prod_empty,mul_one] using h

lemma inc_prob {n : ℕ} {t : Fin (n+1) → ℝ} (ht : Monotone t) (c : Fin n → ℕ)
    (b : ℝ) (hb : 0 ≤ b) :
    P (inc b t c) = ENNReal.ofReal (mass t c) := by
  let A : ℕ → Set Space := fun m => {w | count w b = m}
  have hA (m : ℕ) : MeasurableSet (A m) :=
    measurableSet_eq_fun_of_countable (count_meas b) measurable_const
  have hd : Pairwise (fun i j => Disjoint (A i) (A j)) := by
    intro i j hij
    exact disjoint_left.mpr fun w hi hj => hij (Eq.trans (Eq.symm hi) hj)
  have hd' : Pairwise (fun i j => Disjoint (joint 0 b i t c) (joint 0 b j t c)) := by
    intro i j hij
    exact disjoint_left.mpr fun w hi hj => hij (hi.2.1.symm.trans hj.2.1)
  have eu : (⋃ m, A m) = univ := by
    ext w
    simp [A]
  have ei : inc b t c = ⋃ m, joint 0 b m t c := by
    ext w
    simp only [mem_iUnion,joint,mem_setOf_eq,count_zero,true_and]
    constructor
    · exact fun hw => ⟨count w b,rfl,hw⟩
    · rintro ⟨m,hm,hw⟩
      exact hw
  have hs : (∑' m, P (A m)) = 1 := by
    rw [← measure_iUnion hd hA,eu,measure_univ]
  rw [ei,measure_iUnion hd' (fun m => joint_meas 0 b m t c)]
  calc
    _ = ∑' m, P (A m) * ENNReal.ofReal (mass t c) := by
      apply tsum_congr
      intro m
      rw [joint_prob n t ht c m 0 b le_rfl hb,ENNReal.ofReal_mul (q_nonneg hb m)]
      exact congrArg (fun z => z * ENNReal.ofReal (mass t c)) (count_prob b hb m).symm
    _ = _ := by rw [ENNReal.tsum_mul_right,hs,one_mul]

def increments {n : ℕ} (t : Fin (n+1) → ℝ) (c : Fin n → ℕ) : Set Space :=
  {w | ∀ i : Fin n, count w (t i.succ) = count w (t i.castSucc) + c i}

lemma increments_eq {n : ℕ} (t : Fin (n+1) → ℝ) (c : Fin n → ℕ) :
    increments t c = inc (t 0) t c := by
  have e (i : Fin (n+1)) : t 0 + (t i - t 0) = t i := by ring
  simp only [increments,inc,e]

lemma increments_prob {n : ℕ} {t : Fin (n+1) → ℝ} (h0 : 0 ≤ t 0)
    (ht : Monotone t) (c : Fin n → ℕ) :
    (P (increments t c)).toReal =
      ∏ i : Fin n, (Real.exp (-(t i.succ-t i.castSucc)) *
        (t i.succ-t i.castSucc)^(c i) / ((c i).factorial : ℝ)) := by
  rw [increments_eq,inc_prob ht c _ h0,ENNReal.toReal_ofReal (mass_nonneg ht c)]
  simp only [mass,q,sub_zero]

-- Two independent exponential renewal streams supply the required Poisson primitives.
abbrev sample := Space × Space

abbrev par : WholeReference.Parameter :=
  ⟨1,0,sample,inferInstance⟩

abbrev src (b : Bool) : WholeReference.Primitive par :=
  Sum.inl (Sum.inl ((0 : Fin 1),b))

def coord (b : Bool) (w : sample) : Space := if b then w.2 else w.1

lemma coord_meas (b : Bool) : Measurable (coord b) := by
  cases b
  · exact measurable_fst
  · exact measurable_snd

def law : Measure sample := P.prod P

local instance law_prob : IsProbabilityMeasure law := by
  unfold law
  infer_instance

lemma coord_law (b : Bool) (s : Set Space) :
    law (coord b ⁻¹' s) = P s := by
  cases b
  · have e : coord false ⁻¹' s = s ×ˢ (univ : Set Space) := by
      ext w
      simp [coord]
    rw [e,law,Measure.prod_prod,measure_univ,mul_one]
  · have e : coord true ⁻¹' s = (univ : Set Space) ×ˢ s := by
      ext w
      simp [coord]
    rw [e,law,Measure.prod_prod,measure_univ,one_mul]

def Pull (b : Bool) (s : Set sample) : Prop :=
  ∃ u : Set Space, MeasurableSet u ∧ s = coord b ⁻¹' u

lemma pull_univ (b : Bool) : Pull b univ :=
  ⟨univ,MeasurableSet.univ,by simp⟩

lemma pull_empty (b : Bool) : Pull b ∅ :=
  ⟨∅,MeasurableSet.empty,by simp⟩

lemma pull_inter (b : Bool) {s t : Set sample} (hs : Pull b s) (ht : Pull b t) :
    Pull b (s ∩ t) := by
  obtain ⟨u,hu,rfl⟩ := hs
  obtain ⟨v,hv,rfl⟩ := ht
  exact ⟨u ∩ v,hu.inter hv,rfl⟩

lemma pull_indep {s t : Set sample} (hs : Pull false s) (ht : Pull true t) :
    law (s ∩ t) = law s * law t := by
  obtain ⟨u,hu,rfl⟩ := hs
  obtain ⟨v,hv,rfl⟩ := ht
  rw [coord_law,coord_law]
  change (P.prod P) (u ×ˢ v) = _
  rw [Measure.prod_prod]

def controlled (i : WholeReference.Primitive par) (s : Set sample) : Prop :=
  (i = src false ∧ Pull false s) ∨
  (i = src true ∧ Pull true s) ∨ s = ∅ ∨ s = univ

lemma controlled_other (i : WholeReference.Primitive par) (s : Set sample)
    (h : controlled i s) (b : Bool) (hi : i ≠ src (!b)) : Pull b s := by
  rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩ | rfl | rfl
  · cases b
    · exact h
    · exact False.elim (hi rfl)
  · cases b
    · exact False.elim (hi rfl)
    · exact h
  · exact pull_empty b
  · exact pull_univ b

def allEvents (A : Finset (WholeReference.Primitive par))
    (E : WholeReference.Primitive par → Set sample) : Set sample :=
  {w | ∀ i ∈ A, w ∈ E i}

lemma all_insert (A : Finset (WholeReference.Primitive par))
    (E : WholeReference.Primitive par → Set sample) (i : WholeReference.Primitive par) :
    allEvents (insert i A) E = E i ∩ allEvents A E := by
  ext w
  constructor
  · intro h
    exact ⟨h i (Finset.mem_insert_self _ _),fun j hj => h j (Finset.mem_insert.mpr (Or.inr hj))⟩
  · rintro ⟨hi,hs⟩ j hj
    rcases Finset.mem_insert.mp hj with rfl | ha
    · exact hi
    · exact hs j ha

lemma all_pull (A : Finset (WholeReference.Primitive par))
    (E : WholeReference.Primitive par → Set sample) (b : Bool)
    (h : ∀ i ∈ A, Pull b (E i)) : Pull b (allEvents A E) := by
  induction A using Finset.induction_on with
  | empty =>
    have e : allEvents ∅ E = univ := by
      ext w
      simp [allEvents]
    rw [e]
    exact pull_univ b
  | @insert i A hi ih =>
    rw [all_insert]
    exact pull_inter b (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert.mpr (Or.inr hj)))

lemma independence (A : Finset (WholeReference.Primitive par))
    (E : WholeReference.Primitive par → Set sample)
    (h : ∀ i ∈ A, controlled i (E i)) :
    law (allEvents A E) = ∏ i ∈ A, law (E i) := by
  induction A using Finset.induction_on with
  | empty =>
    have e : allEvents ∅ E = univ := by
      ext w
      simp [allEvents]
    rw [e,measure_univ,Finset.prod_empty]
  | @insert i A hi ih =>
    have hA : ∀ j ∈ A, controlled j (E j) :=
      fun j hj => h j (Finset.mem_insert.mpr (Or.inr hj))
    rw [all_insert,Finset.prod_insert hi,← ih hA]
    rcases h i (Finset.mem_insert_self _ _) with ⟨rfl,hs⟩ | ⟨rfl,hs⟩ | hs | hs
    · apply pull_indep hs
      apply all_pull
      intro j hj
      exact controlled_other j _ (hA j hj) true (fun e => hi (e ▸ hj))
    · rw [inter_comm,mul_comm]
      apply pull_indep _ hs
      apply all_pull
      intro j hj
      exact controlled_other j _ (hA j hj) false (fun e => hi (e ▸ hj))
    · rw [hs,empty_inter,measure_empty,zero_mul]
    · rw [hs,univ_inter,measure_univ,one_mul]

-- Beyond the admitted horizon the artificial pole forces the submitted clock to drop to zero.
def rate (s : ℝ) : ℝ :=
  if s ≤ 1 then 0 else if s ≤ 2 then 2 else ((s-2)^2)⁻¹

lemma rate_nonneg (s : ℝ) : 0 ≤ rate s := by
  unfold rate
  split_ifs <;> positivity

lemma rate_early {s : ℝ} (hs : s ≤ 1) : rate s = 0 := if_pos hs

lemma rate_ae_early (μ : Measure ℝ) {t : ℝ} (ht : t ≤ 1) :
    rate =ᵐ[μ.restrict (Ioc 0 t)] (fun _ => 0) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact rate_early (hs.2.trans ht)

lemma rate_integrable_early (μ : Measure ℝ) :
    Integrable rate (μ.restrict (Ioc 0 1)) := by
  have h : Integrable (fun _ : ℝ => (0 : ℝ)) (μ.restrict (Ioc 0 1)) := by
    simp
  exact h.congr (rate_ae_early μ le_rfl).symm

lemma rate_clock_early (μ : Measure ℝ) {t : ℝ} (ht : t ≤ 1) :
    (∫ s in Ioc 0 t, rate s ∂μ) = 0 := by
  rw [integral_congr_ae (rate_ae_early μ ht),integral_zero]

lemma rate_two : (∫ s in Icc (0 : ℝ) 2, rate s) = 2 := by
  have he : rate =ᵐ[volume.restrict (Icc (0 : ℝ) 2)]
      (Ioc (1 : ℝ) 2).indicator (fun _ => (2 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    by_cases h : s ≤ 1
    · have hn : s ∉ Ioc (1 : ℝ) 2 := fun h' => (not_lt_of_ge h) h'.1
      rw [rate_early h,indicator_of_not_mem hn]
    · rw [indicator_of_mem (show s ∈ Ioc (1 : ℝ) 2 from ⟨lt_of_not_ge h,hs.2⟩)]
      simp only [rate,if_neg h,if_pos hs.2]
  rw [integral_congr_ae he,integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc]
  have hsub : Ioc (1 : ℝ) 2 ⊆ Icc (0 : ℝ) 2 :=
    fun s hs => ⟨by linarith [hs.1],hs.2⟩
  rw [inter_eq_left.mpr hsub,setIntegral_const,Real.volume_Ioc]
  norm_num

lemma rate_interval {l t : ℝ} (hl : 2 < l) (hlt : l ≤ t) :
    (∫ s in Ioc l t, rate s) = (l-2)⁻¹ - (t-2)⁻¹ := by
  let f : ℝ → ℝ := fun s => ((s-2)^2)⁻¹
  have hf : ContinuousOn f (Icc l t) := by
    apply ContinuousOn.inv₀
    · exact ((continuous_id.sub continuous_const).pow 2).continuousOn
    · intro s hs
      exact pow_ne_zero 2 (sub_ne_zero.mpr (ne_of_gt (hl.trans_le hs.1)))
  have hd : ∀ s ∈ uIcc l t, HasDerivAt (fun y : ℝ => -(y-2)⁻¹) (f s) s := by
    rw [uIcc_of_le hlt]
    intro s hs
    have hn : s-2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (hl.trans_le hs.1))
    have h := (((hasDerivAt_id' s).sub_const 2).inv hn).neg
    convert h using 1
    dsimp only [f]
    ring
  have hint : IntervalIntegrable f volume l t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hlt]
    exact hf
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  rw [intervalIntegral.integral_of_le hlt] at he
  have heq : rate =ᵐ[volume.restrict (Ioc l t)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have h2 := hl.trans hs.1
    have h1 : 1 < s := by linarith
    simp only [rate,if_neg (not_le.mpr h1),if_neg (not_le.mpr h2),f]
  rw [integral_congr_ae heq,he]
  ring

lemma rate_not_integrable {t : ℝ} (ht : 2 < t) :
    ¬ Integrable rate (volume.restrict (Icc 0 t)) := by
  intro h
  let B := ∫ s in Icc (0 : ℝ) t, rate s
  let M := |B| + (t-2)⁻¹ + 1
  have hp : 0 < (t-2)⁻¹ := inv_pos.mpr (sub_pos.mpr ht)
  have hM : (t-2)⁻¹ < M := by
    dsimp only [M]
    linarith [abs_nonneg B]
  have hMp := hp.trans hM
  let l := 2 + M⁻¹
  have hl : 2 < l := lt_add_of_pos_right _ (inv_pos.mpr hMp)
  have hlt : l ≤ t := by
    have hh : M⁻¹ < t-2 := by
      simpa only [one_div,inv_inv] using
        (one_div_lt_one_div_of_lt hp hM : 1 / M < 1 / (t-2)⁻¹)
    dsimp only [l]
    linarith
  have hs : Ioc l t ⊆ Icc (0 : ℝ) t :=
    fun s hs => ⟨by linarith [hs.1],hs.2⟩
  have he : (∫ s in Ioc l t, rate s) ≤ B := by
    have hle : (Ioc l t).indicator rate ≤ᵐ[volume.restrict (Icc 0 t)] rate := by
      apply eventually_of_forall
      intro x
      by_cases hx : x ∈ Ioc l t
      · rw [indicator_of_mem hx]
      · rw [indicator_of_not_mem hx]
        exact rate_nonneg x
    have hi := integral_mono_ae (h.indicator measurableSet_Ioc) h hle
    rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr hs] at hi
    exact hi
  rw [rate_interval hl hlt] at he
  have el : l-2 = M⁻¹ := by
    dsimp only [l]
    ring
  rw [el,inv_inv] at he
  dsimp only [M] at he
  linarith [le_abs_self B]

lemma rate_late {t : ℝ} (ht : 2 < t) : (∫ s in Icc (0 : ℝ) t, rate s) = 0 :=
  integral_undef (rate_not_integrable ht)

def data : WholeReference.Input par where
  law := law
  counts := fun s w =>
    match s with
    | .inl (_,b) => count (coord b w)
    | .inr j => Fin.elim0 j
  initial := fun _ _ => 0
  patience := fun j => Fin.elim0 j
  independentSeed := fun _ => 0
  horizon := 1
  driverRate := fun _ => rate
  exitRate := fun _ _ => 0
  riderRate := fun j => Fin.elim0 j
  boundary := fun n => n
  travel := fun _ j => Fin.elim0 j
  weight := fun _ j => Fin.elim0 j

lemma constant_event {α : Type} [MeasurableSpace α] (x : α) (s : Set sample)
    (hs : @MeasurableSet sample (MeasurableSpace.comap (fun _ : sample => x)
      (inferInstance : MeasurableSpace α)) s) : s = ∅ ∨ s = univ := by
  obtain ⟨u,hu,rfl⟩ := hs
  by_cases h : x ∈ u
  · right
    ext w
    simp [h]
  · left
    ext w
    simp [h]

lemma source_event (b : Bool) (s : Set sample)
    (hs : @MeasurableSet sample (MeasurableSpace.comap
      (fun w : sample => count (coord b w)) inferInstance) s) :
    Pull b s := by
  obtain ⟨u,hu,rfl⟩ := hs
  exact ⟨count ⁻¹' u,process_meas hu,rfl⟩

lemma admissible : (WholeReference.model par).accepts data := by
  refine ⟨by change (0 : ℝ) < 1; norm_num,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change ((0 : ℕ) : ℝ) = 0
    exact Nat.cast_zero
  · intro m n h
    change (m : ℝ) < (n : ℝ)
    exact_mod_cast h
  · intro t
    change ∃ m : ℕ, t < (m : ℝ)
    exact exists_nat_gt t
  · intro i
    refine ⟨⟨fun t _ => rate_nonneg t,rate_integrable_early _⟩,
      ⟨fun t _ => le_rfl,?_⟩⟩
    change Integrable (fun _ : ℝ => (0 : ℝ))
      (StieltjesFunction.id.measure.restrict (Ioc 0 1))
    simp
  · intro j
    exact Fin.elim0 j
  · intro i j
    exact Fin.elim0 j
  · intro j
    exact Fin.elim0 j
  · refine ⟨law_prob,?_,?_,?_,?_,?_⟩
    · intro s
      rcases s with ((⟨i,b⟩ | j) | (⟨j,k⟩ | b))
      · change MeasurableSpace.comap (fun w : sample => count (coord b w))
          inferInstance ≤ (inferInstance : MeasurableSpace sample)
        rintro S ⟨T,hT,rfl⟩
        exact (process_meas.comp (coord_meas b)) hT
      · exact Fin.elim0 j
      · exact Fin.elim0 j
      · cases b
        · change MeasurableSpace.comap (fun _ : sample => fun _ : Fin 1 => (0 : ℕ))
            inferInstance ≤ (inferInstance : MeasurableSpace sample)
          rintro S ⟨T,hT,rfl⟩
          exact (show Measurable (fun _ : sample => fun _ : Fin 1 => (0 : ℕ))
            from measurable_const) hT
        · change MeasurableSpace.comap (fun _ : sample => (0 : ℝ))
            inferInstance ≤ (inferInstance : MeasurableSpace sample)
          rintro S ⟨T,hT,rfl⟩
          exact (show Measurable (fun _ : sample => (0 : ℝ))
            from measurable_const) hT
    · intro A E hE
      apply independence A E
      intro s hs
      have he := hE s hs
      rcases s with ((⟨i,b⟩ | j) | (⟨j,k⟩ | b))
      · have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
        subst i
        cases b
        · exact Or.inl ⟨rfl,source_event false _ he⟩
        · exact Or.inr (Or.inl ⟨rfl,source_event true _ he⟩)
      · exact Fin.elim0 j
      · exact Fin.elim0 j
      · cases b
        · exact Or.inr (Or.inr (constant_event (fun _ : Fin 1 => (0 : ℕ)) _ he))
        · exact Or.inr (Or.inr (constant_event (0 : ℝ) _ he))
    · intro j
      exact Fin.elim0 j
    · intro s w
      rcases s with (⟨i,b⟩ | j)
      · exact ⟨count_zero (coord b w),
          fun a b' ha hab => count_mono (coord b w) ha hab,
          count_right (coord b w),count_onto (coord b w)⟩
      · exact Fin.elim0 j
    · intro s n t c h0 ht
      rcases s with (⟨i,b⟩ | j)
      · change (law (coord b ⁻¹' increments t c)).toReal = _
        rw [coord_law]
        exact increments_prob h0 ht c
      · exact Fin.elim0 j

def run : WholeReference.Run par where
  policy := ⟨fun j => Fin.elim0 j⟩
  pool := fun _ _ _ => 0
  matched := fun _ j => Fin.elim0 j
  poolBefore := fun _ _ _ => 0
  matchedBefore := fun _ j => Fin.elim0 j

lemma run_feasible : (WholeReference.model par).feasible data run := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i w
    refine ⟨rfl,?_⟩
    change Integrable (fun _ : ℝ => (0 : ℝ) * ((0 : ℕ) : ℝ))
      (StieltjesFunction.id.measure.restrict (Ioc 0 1))
    simp
  · intro i w t ht ht'
    refine ⟨⟨fun _ => rfl,?_⟩,?_⟩
    · intro h
      exact ⟨0,le_rfl,h,fun _ _ _ => rfl⟩
    · change (0 : ℕ) +
        count (coord true w)
          (∫ _s in Ioc 0 t, (0 : ℝ) * ((0 : ℕ) : ℝ) ∂StieltjesFunction.id.measure) +
        (∑ j : Fin 0, run.matched i j w t) =
        0 + count (coord false w)
          (∫ s in Ioc 0 t, rate s ∂StieltjesFunction.id.measure)
      change t ≤ (1 : ℝ) at ht'
      rw [rate_clock_early _ ht']
      simp only [zero_mul,integral_zero,count_zero,Finset.univ_eq_empty,
        Finset.sum_empty,zero_add]
  · intro i j
    exact Fin.elim0 j
  · intro j
    exact Fin.elim0 j

def exceptional : sample := (fun _ => 0,fun _ => 0)

lemma exceptional_two : count (coord false exceptional) 2 = 1 := by
  have h : coord false exceptional ∉ good := by
    intro hw
    have h0 := hw.1 0
    exact (lt_irrefl (0 : ℝ)) h0
  rw [count_iff _ (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num [stamp,gap,h]

lemma submitted_impossible :
    ∀ x : (submitted par).Raw data, ¬ (submitted par).feasible data x := by
  intro x hx
  let i : Fin 1 := 0
  let w := exceptional
  let z : ℝ → ℤ := x.2.2.1 i w
  have path := (hx.2.2.2.1 i w).1
  have balance (t : ℝ) (ht : 0 ≤ t) :
      z t = (count (coord false w) (∫ s in Icc (0 : ℝ) t, rate s) : ℤ) := by
    have h := path t
    rw [if_neg (not_lt.mpr ht)] at h
    have e := h.2.2.2
    change z t =
      (((((0 : ℕ) : ℤ) +
        (count (coord false w) (∫ s in Icc (0 : ℝ) t, rate s) : ℤ)) -
        ((∑ j : Fin 0, x.2.1 i j w t) : ℤ)) -
        (count (coord true w)
          (∫ s in Icc (0 : ℝ) t, (0 : ℝ) * (z s : ℝ)) : ℤ)) at e
    simpa only [zero_mul,integral_zero,count_zero,Finset.univ_eq_empty,
      Finset.sum_empty,Nat.cast_zero,zero_add,sub_zero] using e
  have h2 : z 2 = 1 := by
    rw [balance 2 (by norm_num),rate_two]
    change (count (coord false exceptional) 2 : ℤ) = 1
    rw [exceptional_two]
    norm_num
  have h := path 2
  rw [if_neg (by norm_num : ¬ (2 : ℝ) < 0)] at h
  obtain ⟨δ,hδ,hconst⟩ := h.1
  let t : ℝ := 2 + δ/2
  have ht : 2 < t := by
    dsimp only [t]
    linarith
  have hu : t < 2 + δ := by
    dsimp only [t]
    linarith
  have he : z t = z 2 := hconst t ⟨ht.le,hu⟩
  have hz : z t = 0 := by
    rw [balance t (by linarith),rate_late ht,count_zero,Nat.cast_zero]
  rw [hz,h2] at he
  exact zero_ne_one he

lemma failure : ¬ PlanGraph.Equivalent (WholeReference.model par) (submitted par) := by
  apply PlanGraph.refOnly (a := WholeReference.model par) (b := submitted par)
    data run admissible run_feasible
  rintro ⟨x,hx,_,_⟩
  exact submitted_impossible x hx

end PoissonWitness

end

theorem verified : ¬ (∀ p : _root_.WholeReference.Parameter,
    _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p)) := by
  intro h
  exact PoissonWitness.failure (h PoissonWitness.par)

#print axioms verified
