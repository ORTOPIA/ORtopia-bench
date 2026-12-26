
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Data.Complex.Exponential
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Lattice
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Set.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Cardinality
import Mathlib.MeasureTheory.Constructions.Polish
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
-- Audited reusable declarations from the r19 local typed submission.

namespace ModelJudge
set_option autoImplicit false

inductive Sense where
  | min | max
  deriving DecidableEq, Repr

/-- I is the common space of possible inputs, P the business decisions with
    their identities and units, and V the exact reported objective value.
    Each model owns its raw decision type, which may include private auxiliaries. -/
structure Model (I P V : Type) where
  Raw : I → Type
  accepts : I → Prop
  feasible : (i : I) → Raw i → Prop
  observe : (i : I) → Raw i → P
  value : (i : I) → Raw i → V
  sense : Sense

end ModelJudge



namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

open MeasureTheory
open scoped Classical
-- The option space has one extra measurable atom for an absent event.
local instance {α : Type} [MeasurableSpace α] : MeasurableSpace (Option α) :=
  MeasurableSpace.generateFrom
    ({E | ∃ A : Set α, MeasurableSet A ∧ E = Option.some '' A} ∪ {{none}})
structure Parameter where
  drivers : Nat
  passengers : Nat
  Sample : Type
  sigma : MeasurableSpace Sample
instance (p : Parameter) : MeasurableSpace p.Sample := p.sigma
abbrev I (p : Parameter) := Fin p.drivers
abbrev J (p : Parameter) := Fin p.passengers
abbrev Source (p : Parameter) := Sum (I p × Bool) (J p)
abbrev Primitive (p : Parameter) := Sum (Source p) (Sum (J p × Nat) Bool)
structure Input (p : Parameter) where
  law : Measure p.Sample
  counts : Source p → p.Sample → ℝ → Nat
  initial : p.Sample → I p → Nat
  patience : J p → Nat → p.Sample → Nat → ℝ
  independentSeed : p.Sample → ℝ
  horizon : ℝ
  driverRate : I p → ℝ → ℝ
  exitRate : I p → ℝ → ℝ
  riderRate : J p → ℝ → ℝ
  boundary : Nat → ℝ
  travel : I p → J p → Nat → ℝ
  weight : I p → J p → ℝ
structure Plan (p : Parameter) where
  recommendation : J p → Nat → p.Sample → Option (I p)
structure Run (p : Parameter) where
  policy : Plan p
  pool : I p → p.Sample → ℝ → Nat
  matched : I p → J p → p.Sample → ℝ → Nat
  poolBefore : I p → p.Sample → ℝ → Nat
  matchedBefore : I p → J p → p.Sample → ℝ → Nat
abbrev Value (p : Parameter) := p.Sample → ℝ
def clock (f : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in Set.Ioc 0 t, f s ∂StieltjesFunction.id.measure
def riders {p : Parameter} (d : Input p) (j : J p) (ω : p.Sample) (t : ℝ) :=
  d.counts (.inr j) ω (clock (d.riderRate j) t)
def timeOf {p : Parameter} (d : Input p) (j : J p) (k : Nat) (ω : p.Sample) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ k < riders d j ω t}
def abandonment {p : Parameter} (d : Input p) (x : Run p) (i : I p) (ω : p.Sample) (t : ℝ) :=
  d.counts (.inl (i,true)) ω (clock (fun s => d.exitRate i s*(x.pool i ω s : ℝ)) t)
def settled (f : ℝ → Nat) (t : ℝ) (v : Nat) : Prop :=
  (t = 0 → v = f 0) ∧ (0 < t → ∃ a : ℝ, 0 ≤ a ∧ a < t ∧ ∀ s, a < s → s < t → f s = v)
def observed {p : Parameter} (d : Input p) (x : Run p) (j : J p) (k : Nat) (ω : p.Sample) :=
  let t := if k < riders d j ω d.horizon then timeOf d j k ω else d.horizon
  let u := fun s : ℝ => min t (max 0 s)
  ((fun (s : ℝ) (i : I p) => d.counts (.inl (i,false)) ω (clock (d.driverRate i) (u s))),
   (fun (s : ℝ) (l : J p) => riders d l ω (u s)),
   (fun (s : ℝ) (i : I p) => sSup {v : Nat | ∃ t' : ℝ, 0 ≤ t' ∧ t' < u s ∧ abandonment d x i ω t' = v}),
   (fun (s : ℝ) (i : I p) (l : J p) => x.matchedBefore i l ω (u s)),
   (fun (s : ℝ) (i : I p) => x.poolBefore i ω (u s)),
   (fun (l : J p) (n m : Nat) => if (l = j ∧ n < k) ∨
       (l ≠ j ∧ n < riders d l ω d.horizon ∧ timeOf d l n ω < t)
     then some (d.patience l n ω m) else none),
   d.independentSeed ω)
def family {p : Parameter} (d : Input p) : Primitive p → MeasurableSpace p.Sample
  | .inl s => MeasurableSpace.comap (d.counts s) inferInstance
  | .inr (.inl (j,k)) => MeasurableSpace.comap (d.patience j k) inferInstance
  | .inr (.inr false) => MeasurableSpace.comap d.initial inferInstance
  | .inr (.inr true) => MeasurableSpace.comap d.independentSeed inferInstance
def validPrimitives {p : Parameter} (d : Input p) : Prop :=
  IsProbabilityMeasure d.law ∧ (∀ s, family d s ≤ p.sigma) ∧
  -- Independence of complete source processes, initial state, private seed and passenger
  -- patience vectors. A given passenger's patience across successive slots may be correlated.
  (∀ A : Finset (Primitive p), ∀ events : Primitive p → Set p.Sample,
    (∀ s ∈ A, @MeasurableSet _ (family d s) (events s)) →
    d.law {ω | ∀ s ∈ A, ω ∈ events s} = ∏ s ∈ A, d.law (events s)) ∧
  (∀ j k m B, MeasurableSet B →
    d.law {ω | d.patience j k ω m ∈ B} = d.law {ω | d.patience j 0 ω m ∈ B}) ∧
  (∀ s ω, d.counts s ω 0 = 0 ∧
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → d.counts s ω a ≤ d.counts s ω b) ∧
    (∀ t : ℝ, 0 ≤ t → ∃ h : ℝ, 0 < h ∧ ∀ u, t ≤ u → u < t+h → d.counts s ω u = d.counts s ω t) ∧
    (∀ m : Nat, ∃ t : ℝ, 0 ≤ t ∧ d.counts s ω t = m)) ∧
  (∀ s (n : Nat) (t : Fin (n+1) → ℝ) (c : Fin n → Nat), 0 ≤ t 0 → Monotone t →
    (d.law {ω | ∀ k : Fin n, d.counts s ω (t k.succ) = d.counts s ω (t k.castSucc)+c k}).toReal =
    ∏ k : Fin n, (Real.exp (-(t k.succ-t k.castSucc))*(t k.succ-t k.castSucc)^(c k)/(Nat.factorial (c k) : ℝ)))
def evolves {p : Parameter} (d : Input p) (x : Run p) : Prop :=
  (∀ i ω, x.pool i ω 0 = d.initial ω i ∧
    Integrable (fun s => d.exitRate i s*(x.pool i ω s : ℝ)) (StieltjesFunction.id.measure.restrict (Set.Ioc 0 d.horizon))) ∧
  (∀ i ω t, 0 ≤ t → t ≤ d.horizon →
    settled (x.pool i ω) t (x.poolBefore i ω t) ∧
    x.pool i ω t + abandonment d x i ω t + (∑ j, x.matched i j ω t) =
      d.initial ω i+d.counts (.inl (i,false)) ω (clock (d.driverRate i) t)) ∧
  (∀ i j ω t, 0 ≤ t → t ≤ d.horizon →
    settled (x.matched i j ω) t (x.matchedBefore i j ω t) ∧
    x.matched i j ω t = ∑ k ∈ Finset.range (riders d j ω t),
      (if (∃ m, d.boundary m ≤ timeOf d j k ω ∧ timeOf d j k ω < d.boundary (m+1) ∧
        d.travel i j m ≤ d.patience j k ω m) ∧ x.policy.recommendation j k ω = some i then 1 else 0))
def validRate (f : ℝ → ℝ) (T : ℝ) :=
  (∀ t : ℝ, 0 ≤ t → 0 ≤ f t) ∧ Integrable f (StieltjesFunction.id.measure.restrict (Set.Ioc 0 T))

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Run p
  accepts := fun d => 0 < d.horizon ∧ d.boundary 0 = 0 ∧ StrictMono d.boundary ∧
    (∀ t : ℝ, ∃ m, t < d.boundary m) ∧ (∀ i, validRate (d.driverRate i) d.horizon ∧ validRate (d.exitRate i) d.horizon) ∧
    (∀ j, validRate (d.riderRate j) d.horizon) ∧ (∀ i j m, 0 ≤ d.travel i j m ∧ 0 ≤ d.weight i j) ∧
    (∀ j k ω m, 0 ≤ d.patience j k ω m) ∧ validPrimitives d
  feasible := fun d x => evolves d x ∧ ∀ j k,
    @Measurable _ _ (MeasurableSpace.comap (observed d x j k) inferInstance) _ (x.policy.recommendation j k) ∧
    ∀ ω, (riders d j ω d.horizon ≤ k → x.policy.recommendation j k ω = none) ∧
      (k < riders d j ω d.horizon → ∀ i, x.poolBefore i ω (timeOf d j k ω) = 0 → x.policy.recommendation j k ω ≠ some i)
  observe := fun _ x => x.policy
  value := fun d x ω => ∑ i, ∑ j, d.weight i j*(x.matched i j ω d.horizon : ℝ)
  sense := .max
end
end WholeReference

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
abbrev GParam := WholeReference.Parameter
abbrev GInput := WholeReference.Input
abbrev GPlan := WholeReference.Plan
abbrev GValue (p : GParam) := WholeReference.Value p
end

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

-- noise: finite-dimensional distribution of the independent uniform tape.
-- The source independence itself stays in validPrimitives and is preserved
-- by equality of pullback sigma algebras, not just by an a.e. substitution.
def iid01 (μ : Measure p.Sample) (U : p.Sample → UniformTape) : Prop :=
  ∀ S : Finset ℕ, ∀ t : ℕ → Set.Icc (0:ℝ) 1,
  (μ {ω | ∀ k ∈ S, U ω k ≤ t k}).toReal = ∏ k ∈ S, (t k : ℝ)
def tapeFamily (d : GInput p) (U : p.Sample → UniformTape) : Primitive p → MeasurableSpace p.Sample
  | .inr (.inr true) => MeasurableSpace.comap U inferInstance
  | s => family d s
def independent (μ : Measure p.Sample) (f : Primitive p → MeasurableSpace p.Sample) :=
  ∀ A : Finset (Primitive p), ∀ E : Primitive p → Set p.Sample,
    (∀ s ∈ A, @MeasurableSet _ (f s) (E s)) →
    μ {ω | ∀ s ∈ A, ω ∈ E s} = ∏ s ∈ A, μ (E s)
def encodeTape (d : GInput p) (U : p.Sample → UniformTape) : GInput p :=
  { d with independentSeed := fun ω => codec.symm (U ω) }
theorem familyEq (d : GInput p) (U : p.Sample → UniformTape) :
    family (encodeTape d U) = tapeFamily d U := by
  obtain ⟨s,e,hm⟩ := exactSource (p:=p) U
  have eq : (fun ω => codec.symm (U ω)) = s := by
    funext ω
    rw [← e ω,codec.symm_apply_apply]
  funext a
  rcases a with a|a
  · rfl
  rcases a with a|a
  · rfl
  cases a
  · rfl
  · change MeasurableSpace.comap (fun ω => codec.symm (U ω)) inferInstance = _
    rw [eq]
    exact hm
theorem recoverUniform (d : GInput p) (U : p.Sample → UniformTape) :
    ((∀ ω, codec ((encodeTape d U).independentSeed ω) = U ω) ∧
    (iid01 (p:=p) d.law (fun ω => codec ((encodeTape d U).independentSeed ω)) ↔
     iid01 (p:=p) d.law U) ∧
    (independent d.law (family (encodeTape d U)) ↔ independent d.law (tapeFamily d U))) := by
  have eq : (fun ω => codec ((encodeTape d U).independentSeed ω)) = U := by
    funext ω
    exact codec.apply_symm_apply _
  exact ⟨congrFun eq, by rw [eq], by rw [familyEq]⟩
-- Given the encoded input, the same rule is admissible and earns exactly
-- the same reward at every history. No expected-value replacement.
theorem pointwiseRule (d : GInput p) (hd : (gold p).accepts d) (x : Run p) :
    (gold p).feasible d x ↔
    (rawWithTape p).feasible d x ∧ ∀ ω, (gold p).value d x ω=(rawWithTape p).value d x ω := by
  have eq : (rawWithTape p).feasible d x = (raw p).feasible d x := by
    dsimp only [rawWithTape]
    simp only [sameHistory]
    rfl
  rw [eq]
  constructor
  · intro h
    have a := (sameRules d hd x).mp h
    exact ⟨a,congrFun (reward d x hd.1.le a)⟩
  · exact fun h => (sameRules d hd x).mpr h.1
#print axioms recoverUniform
#print axioms pointwiseRule
end

namespace JointRecommendation
noncomputable section
open WholeReference MeasureTheory
variable {p : GParam}
def inputLaw (d : GInput p) (U : p.Sample → UniformTape) :=
  iid01 (p:=p) d.law U ∧ (∀ s, tapeFamily d U s ≤ p.sigma) ∧
    independent d.law (tapeFamily d U)
theorem acceptsTape (d : GInput p) (hd : (gold p).accepts d)
    (U : p.Sample → UniformTape) (h : inputLaw d U) :
    (gold p).accepts (encodeTape d U) ∧
    iid01 (p:=p) d.law (fun ω => codec ((encodeTape d U).independentSeed ω)) := by
  obtain ⟨t,b,m,inf,rates,pass,cost,pat,ok⟩ := hd
  refine ⟨⟨t,b,m,inf,rates,pass,cost,pat,ok.1,?_,?_,ok.2.2.2⟩, (recoverUniform d U).2.1.mpr h.1⟩
  · rw [familyEq]
    exact h.2.1
  · exact (recoverUniform d U).2.2.mpr h.2.2
def commonBest (M : ModelJudge.Model (GInput p) (GPlan p) (GValue p)) (d : GInput p) :=
  ∃ x : M.Raw d, M.feasible d x ∧ ∀ ω, ∀ y : M.Raw d, M.feasible d y → M.value d y ω ≤ M.value d x ω
theorem commonOptimum (d : GInput p) (hd : (gold p).accepts d)
    (U : p.Sample → UniformTape) (h : inputLaw d U) :
    commonBest (gold p) (encodeTape d U) ↔ commonBest (rawWithTape p) (encodeTape d U) := by
  let D := encodeTape d U
  have ok := (acceptsTape d hd U h).1
  have lift (x : Run p) := pointwiseRule D ok x
  have down (x : Run p) (hx : (rawWithTape p).feasible D x) : (gold p).feasible D x ∧
      ∀ ω, (gold p).value D x ω=(rawWithTape p).value D x ω := by
    have f : (raw p).feasible D x := by
      dsimp only [rawWithTape] at hx
      simp only [sameHistory] at hx
      exact hx
    have hg := (sameRules D ok x).mpr f
    exact ⟨hg,((lift x).mp hg).2⟩
  constructor
  · rintro ⟨x,hx,top⟩
    obtain ⟨f,e⟩ := (lift x).mp hx
    refine ⟨x,f,?_⟩
    intro ω y hy
    obtain ⟨g,w⟩ := down y hy
    exact (w ω).symm.trans_le ((top ω y g).trans_eq (e ω))
  · rintro ⟨x,hx,top⟩
    obtain ⟨f,e⟩ := down x hx
    refine ⟨x,f,?_⟩
    intro ω y hy
    obtain ⟨g,w⟩ := (lift y).mp hy
    exact (w ω).trans_le ((top ω y g).trans_eq (e ω).symm)
#print axioms acceptsTape
#print axioms commonOptimum
end
end JointRecommendation

namespace JointRecommendation
noncomputable section
open WholeReference MeasureTheory
variable {p : GParam}
local instance {α : Type} [MeasurableSpace α] : MeasurableSpace (Option α) :=
  MeasurableSpace.generateFrom
    ({E | ∃ A : Set α, MeasurableSet A ∧ E = Option.some '' A} ∪ {{none}})
def usingTape (d : GInput p) (U : p.Sample → UniformTape) (x : Run p) : Prop :=
  realTime d x ∧ ∀ j k,
    (∀ b, @MeasurableSet _ (MeasurableSpace.comap
        (fun ω => (historyOnly d x j k ω,U ω)) inferInstance)
        {ω | Present d j k ω ∧ x.policy.recommendation j k ω=b}) ∧
    onTime d x j k ∧ ∀ ω, Present d j k ω → ∀ i,
      x.policy.recommendation j k ω=some i → 1 ≤ x.poolBefore i ω (stamp d j k ω)
theorem commonHistory (d : GInput p) (U : p.Sample → UniformTape) (x : Run p) :
    (rawWithTape p).feasible (encodeTape d U) x ↔ usingTape d U x := by
  have e (j : J p) (k : ℕ) :
      streamObs codec (encodeTape d U) x j k = fun ω => (historyOnly d x j k ω,U ω) := by
    funext ω
    exact Prod.ext rfl ((recoverUniform d U).1 ω)
  dsimp only [rawWithTape]
  simp only [e]
  rfl
theorem fullStream (d : GInput p) (hd : (gold p).accepts d)
    (U : p.Sample → UniformTape) (h : inputLaw d U)
    (π : Plan p) (y : GValue p) :
    (∃ x : Run p, usingTape d U x ∧ x.policy=π ∧
      (∀ i j ω t, 0≤t → t≤d.horizon → x.matched i j ω t = dispatch d x i j ω t) ∧
      (raw p).value d x=y) ↔
    ∃ x : Run p, (gold p).feasible (encodeTape d U) x ∧ x.policy=π ∧
      (gold p).value (encodeTape d U) x=y := by
  have ok := (acceptsTape d hd U h).1
  have same (x : Run p) :
      (rawWithTape p).feasible (encodeTape d U) x ↔ (raw p).feasible (encodeTape d U) x := by
    dsimp only [rawWithTape]
    simp only [sameHistory]
    rfl
  constructor
  · rintro ⟨x,hx,rfl,_,rfl⟩
    have hr := (same x).mp ((commonHistory d U x).mpr hx)
    exact ⟨x,(sameRules _ ok _).mpr hr,rfl,reward _ x ok.1.le hr⟩
  · rintro ⟨x,hx,rfl,rfl⟩
    have hr := (sameRules _ ok _).mp hx
    exact ⟨x,(commonHistory d U x).mp ((same x).mpr hr),rfl,
      fun i j ω t lt up => (hr.1.2.2 i j ω t lt up).2,(reward _ x ok.1.le hr).symm⟩
#print axioms commonHistory
#print axioms fullStream
end
end JointRecommendation


namespace JointRecommendation
noncomputable section
open WholeReference MeasureTheory
variable {p : GParam}
-- Recover the exact level-set hitting time in the printed reference, not merely
-- its threshold analogue. Every count level is visited by the unscaled clock.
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
theorem exactEpoch (d : GInput p) (hd : (gold p).accepts d) (j : J p) (k : ℕ) (ω : p.Sample)
    (hp : Present d j k ω) :
    IsLeast {t : ℝ | 0 ≤ t ∧ riders d j ω t = k+1} (stamp d j k ω) := by
  rw [stampEq d hd j k ω hp]
  obtain ⟨ht,hub,hc⟩ := epochHit d hd j k ω hp
  let s := timeOf d j k ω
  have least (t : ℝ) (ht : 0 ≤ t) (he : riders d j ω t = k+1) : s ≤ t := by
    apply csInf_le (s:={t : ℝ | 0 ≤ t ∧ k < riders d j ω t}) ⟨0,fun _ h => h.1⟩
    exact ⟨ht,by rw [he]; exact Nat.lt_succ_self k⟩
  refine ⟨⟨ht,?_⟩,fun t h => least t h.1 h.2⟩
  have hn := hd.2.2.2.2.2.2.2.2.2.2.2.2.1 (.inr j) ω
  obtain ⟨u,hu,e⟩ := hn.2.2.2 (k+1)
  by_cases h : u ≤ clock (d.riderRate j) s
  · have hi : IntegrableOn (d.riderRate j) (Set.Ioc 0 s) μtime :=
      (show IntegrableOn _ (Set.Ioc 0 d.horizon) μtime from (hd.2.2.2.2.2.1 j).2).mono_set (Set.Ioc_subset_Ioc_right hub)
    have hz : ContinuousOn (clock (d.riderRate j)) (Set.Icc 0 s) :=
      intervalIntegral.continuousOn_primitive (integrableOn_Icc_iff_integrableOn_Ioc.mpr hi)
    obtain ⟨t,tt,et⟩ := intermediate_value_Icc ht hz
      (show u ∈ Set.Icc (clock (d.riderRate j) 0) (clock (d.riderRate j) s) from
        ⟨by simpa [clock] using hu,h⟩)
    have ev : riders d j ω t = k+1 := by unfold riders; rw [et,e]
    exact congrArg (riders d j ω) (le_antisymm (least t tt.1 ev) tt.2) |>.trans ev
  · have hnz : 0 ≤ clock (d.riderRate j) s :=
      setIntegral_nonneg measurableSet_Ioc fun z hz => (hd.2.2.2.2.2.1 j).1 z (le_of_lt hz.1)
    exact le_antisymm ((hn.2.1 _ _ hnz (le_of_not_ge h)).trans_eq e) hc
theorem allRecommendations (d : GInput p) (hd : (gold p).accepts d)
    (U : p.Sample → UniformTape) (h : inputLaw d U)
    (π : Plan p) (y : GValue p) :
    (∃ x : Run p, usingTape d U x ∧ x.policy=π ∧ (raw p).value d x=y) ↔
    ∃ x : Run p, (gold p).feasible (encodeTape d U) x ∧ x.policy=π ∧
      (∀ j k ω, Present d j k ω →
        IsLeast {t : ℝ | 0 ≤ t ∧ riders d j ω t = k+1} (stamp d j k ω)) ∧
      (gold p).value (encodeTape d U) x=y := by
  constructor
  · rintro ⟨x,hx,a,b⟩
    obtain ⟨z,hz,u,v⟩ := (fullStream d hd U h π y).mp
      ⟨x,hx,a,fun i j ω t l r => (hx.1.2.2 i j ω t l r).2,b⟩
    exact ⟨z,hz,u,exactEpoch d hd,v⟩
  · rintro ⟨z,hz,a,_,b⟩
    obtain ⟨x,hx,u,_,v⟩ := (fullStream d hd U h π y).mpr ⟨z,hz,a,b⟩
    exact ⟨x,hx,u,v⟩
#print axioms exactEpoch
#print axioms allRecommendations
end
end JointRecommendation
