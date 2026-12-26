import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Cardinality
import Mathlib.MeasureTheory.Constructions.Polish
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral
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
-- import Mathlib.Data.Real.Cardinality
-- import Mathlib.MeasureTheory.Constructions.Polish
-- import Mathlib.MeasureTheory.Integral.DominatedConvergence
-- import Mathlib.MeasureTheory.Integral.IntervalIntegral
open WholeReference MeasureTheory Filter
open scoped BigOperators Topology
open private WholeReference.clock WholeReference.riders WholeReference.timeOf WholeReference.abandonment
   WholeReference.settled WholeReference.observed WholeReference.evolves WholeReference.validRate WholeReference.validPrimitives from WholeReference
local instance {α : Type} [MeasurableSpace α] : MeasurableSpace (Option α) :=
  MeasurableSpace.generateFrom
    ({E | ∃ A : Set α, MeasurableSet A ∧ E = Option.some '' A} ∪ {{none}})
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000
variable {p : GParam}


abbrev μtime := StieltjesFunction.id.measure
local instance : NoAtoms StieltjesFunction.id.measure := by
  constructor
  intro t
  rw [StieltjesFunction.measure_singleton]
  have idc : Continuous (StieltjesFunction.id : ℝ → ℝ) := continuous_id
  have he : Function.leftLim (StieltjesFunction.id : ℝ → ℝ) t = (StieltjesFunction.id : ℝ → ℝ) t := by
    unfold Function.leftLim
    split
    · rfl
    · have ht : Preorder.topology ℝ = (inferInstance : TopologicalSpace ℝ) := (@OrderTopology.topology_eq_generate_intervals ℝ _ _ _).symm
      rw [ht]
      exact ((idc.continuousAt (x:=t)).continuousWithinAt (s := Set.Iio t)).tendsto.limUnder_eq
  rw [he,sub_self,ENNReal.ofReal_zero]
def Present (d : GInput p) (j : J p) (k : ℕ) (ω : p.Sample) := k < WholeReference.riders d j ω d.horizon
theorem rateMon {f : ℝ → ℝ} {T s t : ℝ} (h : WholeReference.validRate f T) (hst : s ≤ t) (ht : t ≤ T) :
    WholeReference.clock f s ≤ WholeReference.clock f t := by
  have hi : IntegrableOn f (Set.Ioc 0 T) μtime := h.2
  apply setIntegral_mono_set (hi.mono_set (Set.Ioc_subset_Ioc_right ht))
  · filter_upwards [ae_restrict_mem (μ := μtime) (measurableSet_Ioc (a := (0:ℝ)) (b := t))] with z hz
    exact h.1 z (le_of_lt hz.1)
  · exact Filter.eventually_of_forall fun z hz => Set.Ioc_subset_Ioc_right hst hz

theorem rightStable {T s : ℝ} {f : ℝ → ℝ} (h : WholeReference.validRate f T) (hs : 0 ≤ s) (hst : s < T)
    (d : GInput p) (hd : (gold p).accepts d) (src : Source p) (ω : p.Sample) :
    ∃ r, s < r ∧ r ≤ T ∧ ∀ t, s ≤ t → t ≤ r →
      d.counts src ω (WholeReference.clock f t) = d.counts src ω (WholeReference.clock f s) := by
  have ha := hd.2.2.2.2.2.2.2.2.2.2.2.2.1 src ω
  have hp : 0 ≤ WholeReference.clock f s := setIntegral_nonneg measurableSet_Ioc fun t ht => h.1 t (le_of_lt ht.1)
  obtain ⟨ε,hε,hu⟩ := ha.2.2.1 _ hp
  have hi : IntegrableOn f (Set.Ioc 0 T) μtime := h.2
  have hz : ContinuousOn (WholeReference.clock f) (Set.Icc 0 T) :=
    intervalIntegral.continuousOn_primitive (integrableOn_Icc_iff_integrableOn_Ioc.mpr hi)
  obtain ⟨δ,hδ,hc⟩ := Metric.continuousWithinAt_iff.mp (hz s ⟨hs,hst.le⟩) ε hε
  refine ⟨min T (s+δ/2),lt_min hst (by linarith),min_le_left _ _,?_⟩
  intro t hst' ht
  have hm := (le_min_iff.mp ht)
  have hv := hc (show t ∈ Set.Icc 0 T from ⟨hs.trans hst',hm.1⟩)
    (show dist t s < δ by rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hst')];linarith [hm.2])
  apply hu _ (rateMon h hst' hm.1)
  rw [Real.dist_eq,abs_lt] at hv
  linarith [hv.2]

theorem epochHit (d : GInput p) (hd : (gold p).accepts d) (j : J p) (k : ℕ) (ω : p.Sample)
    (h : Present d j k ω) :
    0 ≤ WholeReference.timeOf d j k ω ∧ WholeReference.timeOf d j k ω ≤ d.horizon ∧
    k < WholeReference.riders d j ω (WholeReference.timeOf d j k ω) := by
  let S := {t : ℝ | 0 ≤ t ∧ k < WholeReference.riders d j ω t}
  let s := WholeReference.timeOf d j k ω
  have hh : d.horizon ∈ S := ⟨hd.1.le,h⟩
  have hn : S.Nonempty := ⟨_,hh⟩
  have hs : 0 ≤ s := le_csInf hn (fun _ h => h.1)
  have ub : s ≤ d.horizon := csInf_le (show BddBelow S from ⟨0,fun _ h => h.1⟩) hh
  refine ⟨hs,ub,?_⟩
  rcases ub.eq_or_lt with e | lt
  · change k < WholeReference.riders d j ω s
    rw [e]; exact h
  obtain ⟨r,hr,_,he⟩ := rightStable (hd.2.2.2.2.2.1 j) hs lt d hd (.inr j) ω
  obtain ⟨a,ha,ar⟩ := exists_lt_of_csInf_lt hn hr
  have ba : s ≤ a := csInf_le (show BddBelow S from ⟨0,fun _ h => h.1⟩) ha
  have eq : WholeReference.riders d j ω a = WholeReference.riders d j ω s := he a ba ar.le
  exact lt_of_lt_of_eq ha.2 eq

abbrev visible (d : GInput p) (x : Run p) (j : J p) (k : ℕ) :=
  MeasurableSpace.comap (WholeReference.observed d x j k) inferInstance
theorem arrivalKnown (d : GInput p) (hd : (gold p).accepts d) (x : Run p) (j : J p) (k : ℕ) :
    @MeasurableSet _ (visible d x j k) {ω | Present d j k ω} := by
  letI : MeasurableSpace p.Sample := visible d x j k
  have hm : Measurable (WholeReference.observed d x j k) := Measurable.of_comap_le le_rfl
  have u := (measurable_pi_apply j).comp ((measurable_pi_apply d.horizon).comp hm.snd.fst)
  have q := u (show MeasurableSet {a : ℕ | k < a} from (Set.to_countable _).measurableSet)
  convert q using 1
  ext ω
  by_cases hp : Present d j k ω
  · have he := epochHit d hd j k ω hp
    simp [Set.mem_preimage,Function.comp,WholeReference.observed,hp,show k < WholeReference.riders d j ω d.horizon from hp, min_eq_left he.2.1,he.2.2, max_eq_right hd.1.le]
  · simp [Set.mem_preimage,Function.comp,WholeReference.observed,hp,Present,show ¬k < WholeReference.riders d j ω d.horizon from hp, max_eq_right hd.1.le]


theorem singleChoice (p : GParam) (b : Option (I p)) : MeasurableSet ({b} : Set (Option (I p))) := by
  apply MeasurableSpace.measurableSet_generateFrom
  cases b with
  | none => exact Or.inr rfl
  | some i => exact Or.inl ⟨{i},measurableSet_singleton i,by simp⟩

def events (d : GInput p) (x : Run p) (j : J p) (k : ℕ) :=
  ∀ b, @MeasurableSet _ (visible d x j k)
    {ω | Present d j k ω ∧ x.policy.recommendation j k ω = b}
def onTime (d : GInput p) (x : Run p) (j : J p) (k : ℕ) :=
  ∀ ω, ¬Present d j k ω → x.policy.recommendation j k ω = none
theorem causal (d : GInput p) (hd : (gold p).accepts d) (x : Run p) (j : J p) (k : ℕ)
    (hs : onTime d x j k) :
    @Measurable _ _ (visible d x j k) _ (x.policy.recommendation j k) ↔ events d x j k := by
  letI : MeasurableSpace p.Sample := visible d x j k
  have known := arrivalKnown d hd x j k
  constructor
  · intro h b
    exact known.inter (h (singleChoice p b))
  · intro h
    apply measurable_to_countable
    intro ω
    cases e : x.policy.recommendation j k ω with
    | none =>
      convert (h none).union known.compl using 1
      ext a
      by_cases ha : Present d j k a
      · simp [ha]
      · simp [ha,hs a ha]
    | some i =>
      convert h (some i) using 1
      ext a
      by_cases ha : Present d j k a
      · simp [ha]
      · simp [ha,hs a ha]


def stamp (d : GInput p) (j : J p) (k : ℕ) (ω : p.Sample) :=
  sInf {t : ℝ | 0 ≤ t ∧ t ≤ d.horizon ∧ k + 1 ≤ WholeReference.riders d j ω t}
theorem stampEq (d : GInput p) (hd : (gold p).accepts d) (j : J p) (k : ℕ) (ω : p.Sample) (hp : Present d j k ω) :
    stamp d j k ω = WholeReference.timeOf d j k ω := by
  have hz := epochHit d hd j k ω hp
  unfold stamp WholeReference.timeOf
  apply le_antisymm
  · exact csInf_le ⟨0,fun _ h => h.1⟩ hz
  · apply le_csInf (show {t : ℝ | 0 ≤ t ∧ t ≤ d.horizon ∧ k + 1 ≤ WholeReference.riders d j ω t}.Nonempty from ⟨d.horizon,hd.1.le,le_rfl,hp⟩)
    intro t ht
    exact csInf_le ⟨0,fun _ h => h.1⟩ ⟨ht.1,ht.2.2⟩

def period (d : GInput p) (s : ℝ) := sInf {m : ℕ | s < d.boundary (m+1)}
theorem activeCell (d : GInput p) (hd : (gold p).accepts d) (s : ℝ) (hs : 0 ≤ s) :
    ∀ m, (d.boundary m ≤ s ∧ s < d.boundary (m+1)) ↔ m = period d s := by
  have hm := hd.2.2.1
  let A := {m : ℕ | s < d.boundary (m+1)}
  obtain ⟨u,hu⟩ := hd.2.2.2.1 s
  have ha : A.Nonempty := ⟨u,hu.trans (hm (Nat.lt_succ_self _))⟩
  have he : s < d.boundary (period d s+1) := Nat.sInf_mem ha
  have hl : d.boundary (period d s) ≤ s := by
    cases z : period d s with
    | zero => rw [hd.2.1]; exact hs
    | succ n =>
      by_contra! h
      have hi : period d s ≤ n := Nat.sInf_le (show n ∈ A from h)
      omega
  intro m
  constructor
  · rintro ⟨lo,hi⟩
    apply le_antisymm
    · by_contra! lt
      exact (not_le_of_gt he) ((hm.monotone lt).trans lo)
    · exact Nat.sInf_le (show m ∈ A from hi)
  · rintro rfl; exact ⟨hl,he⟩
theorem beforeHorizon (d : GInput p) (hd : (gold p).accepts d) (j : J p) (ω : p.Sample)
    {t : ℝ} (ht : t ≤ d.horizon) :
    WholeReference.riders d j ω t ≤ WholeReference.riders d j ω d.horizon := by
  have ha := hd.2.2.2.2.2.2.2.2.2.2.2.2.1 (.inr j) ω
  have hr := hd.2.2.2.2.2.1 j
  exact ha.2.1 _ _ (setIntegral_nonneg measurableSet_Ioc fun a h => hr.1 a h.1.le) (rateMon hr ht le_rfl)

def dispatch (d : GInput p) (x : Run p) (i : I p) (j : J p) (ω : p.Sample) (t : ℝ) :=
  ∑ k : Fin (WholeReference.riders d j ω t), let m := period d (stamp d j k.val ω)
    if x.policy.recommendation j k.val ω = some i ∧ d.patience j k.val ω m ≥ d.travel i j m then 1 else (0:ℕ)
theorem dispatchEq (d : GInput p) (hd : (gold p).accepts d) (x : Run p) (i : I p) (j : J p) (ω : p.Sample)
    {t : ℝ} (ht : t ≤ d.horizon) :
    dispatch d x i j ω t = ∑ k ∈ Finset.range (WholeReference.riders d j ω t),
      (if (∃ m, d.boundary m ≤ WholeReference.timeOf d j k ω ∧ WholeReference.timeOf d j k ω < d.boundary (m+1) ∧
        d.travel i j m ≤ d.patience j k ω m) ∧ x.policy.recommendation j k ω = some i then 1 else 0) := by
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  have hp : Present d j k.val ω := k.isLt.trans_le (beforeHorizon d hd j ω ht)
  have hr := (epochHit d hd j k.val ω hp).1
  simp only [stampEq d hd j k.val ω hp,← and_assoc,activeCell d hd _ hr,exists_eq_left,ge_iff_le,and_comm]


def realTime (d : GInput p) (x : Run p) : Prop :=
  (∀ i ω, x.pool i ω 0 = d.initial ω i ∧
    Integrable (fun s => d.exitRate i s*(x.pool i ω s : ℝ)) (μtime.restrict (Set.Ioc 0 d.horizon))) ∧
  (∀ i ω t, 0 ≤ t → t ≤ d.horizon →
    WholeReference.settled (x.pool i ω) t (x.poolBefore i ω t) ∧
    (x.pool i ω t : ℤ) = (d.initial ω i : ℤ) + d.counts (.inl (i,false)) ω (WholeReference.clock (d.driverRate i) t)
      - (∑ j, x.matched i j ω t : ℕ) - WholeReference.abandonment d x i ω t) ∧
  (∀ i j ω t, 0 ≤ t → t ≤ d.horizon →
    WholeReference.settled (x.matched i j ω) t (x.matchedBefore i j ω t) ∧
    x.matched i j ω t = dispatch d x i j ω t)
theorem sameDynamics (d : GInput p) (hd : (gold p).accepts d) (x : Run p) :
    WholeReference.evolves d x ↔ realTime d x := by
  unfold WholeReference.evolves realTime
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · refine forall_congr' fun i => forall_congr' fun ω => forall_congr' fun t => imp_congr_right fun _ => imp_congr_right fun _ => and_congr Iff.rfl ?_
    omega
  · refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun ω => forall_congr' fun t => imp_congr_right fun _ => imp_congr_right fun ht => ?_
    rw [dispatchEq d hd x i j ω ht]

def raw (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) where
  Raw := fun _ => Run p
  accepts := (gold p).accepts
  feasible := fun d x => realTime d x ∧ ∀ j k,
    events d x j k ∧ onTime d x j k ∧ ∀ ω, Present d j k ω → ∀ i,
      x.policy.recommendation j k ω = some i → 1 ≤ x.poolBefore i ω (stamp d j k ω)
  observe := fun _ x => x.policy
  value := fun d x ω => ∑ i, ∑ j, d.weight i j*(dispatch d x i j ω d.horizon : ℝ)
  sense := .max

theorem sameRules (d : GInput p) (hd : (gold p).accepts d) (x : Run p) :
    (gold p).feasible d x ↔ (raw p).feasible d x := by
  constructor
  · rintro ⟨e,h⟩
    refine ⟨(sameDynamics d hd x).mp e,?_⟩
    intro j k
    have off : onTime d x j k := fun ω ho => (h j k).2 ω |>.1 (le_of_not_gt ho)
    refine ⟨(causal d hd x j k off).mp (h j k).1,off,?_⟩
    intro ω a i b
    rw [stampEq d hd j k ω a]
    exact Nat.one_le_iff_ne_zero.mpr fun z => ((h j k).2 ω).2 a i z b
  · rintro ⟨e,h⟩
    refine ⟨(sameDynamics d hd x).mpr e,?_⟩
    intro j k
    refine ⟨(causal d hd x j k (h j k).2.1).mpr (h j k).1,?_⟩
    intro ω
    refine ⟨fun h0 => (h j k).2.1 ω (not_lt.mpr h0),?_⟩
    intro a i b y
    have nonzero := (h j k).2.2 ω a i y
    rw [stampEq d hd j k ω a,b] at nonzero
    omega
theorem reward (d : GInput p) (x : Run p) (ht : 0 ≤ d.horizon) (h : (raw p).feasible d x) :
    (gold p).value d x = (raw p).value d x := by
  funext ω
  change (∑ i, ∑ j, d.weight i j*(x.matched i j ω d.horizon : ℝ)) = ∑ i, ∑ j, d.weight i j*(dispatch d x i j ω d.horizon : ℝ)
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [(h.1.2.2 i j ω _ ht le_rfl).2]

theorem fullClaim (p : GParam) : PlanGraph.Equivalent (gold p) (raw p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x h
    have e := (sameRules d hd x).mp h
    exact ⟨x,e,rfl,(reward d x hd.1.le e).symm⟩
  · intro d hd x h
    exact ⟨x,(sameRules d hd x).mpr h,rfl,reward d x hd.1.le h⟩

-- Encode/decode any joint stream. This uses Borel coordinates only; no
-- identification modulo null sets is used in the pointwise formulation.
abbrev UniformTape := ℕ → Set.Icc (0:ℝ) 1
def historyOnly (d : GInput p) (x : Run p) (j : J p) (k : ℕ) (ω : p.Sample) :=
  let o := WholeReference.observed d x j k ω
  (o.1,o.2.1,o.2.2.1,o.2.2.2.1,o.2.2.2.2.1,o.2.2.2.2.2.1)
def streamObs (e : ℝ ≃ᵐ UniformTape) (d : GInput p) (x : Run p) (j : J p) (k : ℕ) (ω : p.Sample) :=
  (historyOnly d x j k ω,e (d.independentSeed ω))
theorem sameHistory (e : ℝ ≃ᵐ UniformTape) (d : GInput p) (x : Run p) (j : J p) (k : ℕ) :
    MeasurableSpace.comap (streamObs e d x j k) inferInstance = visible d x j k := by
  apply le_antisymm
  · letI : MeasurableSpace p.Sample := visible d x j k
    have m : Measurable (WholeReference.observed d x j k) := Measurable.of_comap_le le_rfl
    have y : Measurable (historyOnly d x j k) :=
      m.fst.prod_mk (m.snd.fst.prod_mk (m.snd.snd.fst.prod_mk (m.snd.snd.snd.fst.prod_mk
        (m.snd.snd.snd.snd.fst.prod_mk m.snd.snd.snd.snd.snd.fst))))
    have v : Measurable (streamObs e d x j k) := y.prod_mk (e.measurable.comp m.snd.snd.snd.snd.snd.snd)
    exact v.comap_le
  · letI : MeasurableSpace p.Sample := MeasurableSpace.comap (streamObs e d x j k) inferInstance
    have m : Measurable (streamObs e d x j k) := Measurable.of_comap_le le_rfl
    have y : Measurable (historyOnly d x j k) := m.fst
    have v : Measurable d.independentSeed := by
      have h := e.symm.measurable.comp m.snd
      have z : (e.symm ∘ fun ω => (streamObs e d x j k ω).2) = d.independentSeed := by
        funext ω; exact e.symm_apply_apply _
      rw [z] at h; exact h
    have o : Measurable (WholeReference.observed d x j k) :=
      y.fst.prod_mk (y.snd.fst.prod_mk (y.snd.snd.fst.prod_mk (y.snd.snd.snd.fst.prod_mk
        (y.snd.snd.snd.snd.fst.prod_mk (y.snd.snd.snd.snd.snd.prod_mk v)))))
    exact o.comap_le

theorem uncountableTape : ¬ Countable UniformTape := by
  intro h
  let f : Set.Icc (0:ℝ) 1 → UniformTape := fun u => fun _ => u
  have hi : Function.Injective f := by
    intro a b e;exact congrFun e 0
  have bound := Cardinal.mk_le_aleph0_iff.mpr hi.countable
  rw [Cardinal.mk_Icc_real (by norm_num)] at bound
  exact Cardinal.aleph0_lt_continuum.not_le bound
def codec : ℝ ≃ᵐ UniformTape :=
  PolishSpace.measurableEquivOfNotCountable (fun _ => Cardinal.not_countable_real (Set.to_countable _)) uncountableTape
theorem exactSource (U : p.Sample → UniformTape) :
    ∃ seed : p.Sample → ℝ, (∀ ω, codec (seed ω) = U ω) ∧
    MeasurableSpace.comap seed inferInstance = MeasurableSpace.comap U inferInstance := by
  refine ⟨fun ω => codec.symm (U ω),fun ω => codec.apply_symm_apply _,?_⟩
  apply le_antisymm
  · letI : MeasurableSpace p.Sample := MeasurableSpace.comap U inferInstance
    have h : Measurable U := Measurable.of_comap_le le_rfl
    exact (codec.symm.measurable.comp h).comap_le
  · letI : MeasurableSpace p.Sample := MeasurableSpace.comap (fun ω => codec.symm (U ω)) inferInstance
    have h : Measurable (fun ω => codec.symm (U ω)) := Measurable.of_comap_le le_rfl
    have hh := codec.measurable.comp h
    simpa only [Function.comp_def,MeasurableEquiv.apply_symm_apply] using hh.comap_le

def rawWithTape (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  {raw p with
   feasible := fun d x => realTime d x ∧ ∀ j k,
      (∀ b, @MeasurableSet _ (MeasurableSpace.comap (streamObs codec d x j k) inferInstance)
        {ω | Present d j k ω ∧ x.policy.recommendation j k ω = b}) ∧
      onTime d x j k ∧ ∀ ω, Present d j k ω → ∀ i,
        x.policy.recommendation j k ω = some i → 1 ≤ x.poolBefore i ω (stamp d j k ω)}
theorem rawTapeEquivalent (p : GParam) : PlanGraph.Equivalent (gold p) (rawWithTape p) := by
  have eq : rawWithTape p = raw p := by
    unfold rawWithTape
    simp only [sameHistory]
    rfl
  rw [eq]
  exact fullClaim p

end
#print axioms sameHistory
#print axioms uncountableTape
#print axioms exactSource
#print axioms rawTapeEquivalent
#print axioms rightStable
#print axioms epochHit
#print axioms arrivalKnown
#print axioms causal
#print axioms activeCell
#print axioms dispatchEq
#print axioms sameRules
#print axioms reward
#print axioms fullClaim



#check fullClaim

#check sameHistory
#check uncountableTape
#check exactSource
#check rawTapeEquivalent
#check rightStable
#check epochHit
#check arrivalKnown
#check causal
#check activeCell
#check dispatchEq
#check sameRules
#check reward
#check fullClaim
