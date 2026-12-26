import Lean
import WholeReference
import PlanGraph

import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.Data.Complex.Exponential
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Lattice
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Set.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Instances.Real
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
namespace ViaP0059
-- Spell out the hidden helper functions of the public model. The equality
-- to the exported model is checked by the kernel before any transfer.
namespace Aliases
open WholeReference

open scoped BigOperators
set_option autoImplicit false
noncomputable section

open MeasureTheory
def consumed {p : Parameter} (a : Action p) (i : I p) :=
  2*a i i + (∑ j : I p, if j < i then a j i else 0) + ∑ j : I p, if i < j then a i j else 0
def admissible {p : Parameter} (v : Count p) (a : Action p) :=
  (∀ i, consumed a i ≤ v i) ∧ (∀ i j, j < i → a i j = 0)
def remaining {p : Parameter} (v : Count p) (a : Action p) : Count p :=
  fun i => v i - consumed a i
def changed {p : Parameter} (v : Count p) (tag : I p × Bool) : Count p :=
  fun i => if tag.1 = i then (if tag.2 then v i+1 else v i-1) else v i
-- The original recursion has private equation-compiler declarations.
-- Use the imported function itself. The elaborator only resolves a name,
-- which must refer to WholeReference.after in the loaded environment.
open Lean Elab Term in
elab "importedAfter" parameter:term:max : term => do
  let env ← getEnv
  let hits := env.constants.toList.filter (fun entry =>
    privateToUserName? entry.1 == some `WholeReference.after)
  match hits with
  | [(key,_)] => return mkApp (mkConst key) (← elabTerm parameter none)
  | _ => throwError "Expected one WholeReference.after"
def after {p : Parameter} : Path p → Nat → Count p := importedAfter p
theorem afterZero {p : Parameter} (ω : Path p) : after ω 0 = (fun _ => 0) := rfl
theorem afterSucc {p : Parameter} (ω : Path p) (n : Nat) :
    after ω (n+1) = remaining (changed (after ω n) (ω n).1.2) (ω n).2 := rfl
def before {p : Parameter} (ω : Path p) (n : Nat) :=
  changed (after ω n) (ω n).1.2
def history {p : Parameter} (ω : Path p) (n : Nat) : Fin n → Step p := fun i => ω i.val
def epoch {p : Parameter} (ω : Path p) (n : Nat) :=
  ∑ r ∈ Finset.range (n+1), (ω r).1.1
def rate {p : Parameter} (d : Input p) (v : Count p) (tag : I p × Bool) :=
  if tag.2 then d.arrival tag.1 else d.departure tag.1*(v tag.1 : ℝ)
def totalRate {p : Parameter} (d : Input p) (v : Count p) :=
  ∑ i, (d.arrival i+d.departure i*(v i : ℝ))
def gain {p : Parameter} (d : Input p) (a : Action p) :=
  ∑ i : I p, ∑ j : I p, if i ≤ j then d.reward i j*(a i j : ℝ) else 0
def rules {p : Parameter} (d : Input p) (r : Run p) : Prop :=
  IsProbabilityMeasure r.law ∧
  (∀ n a, Measurable (fun h : (Fin n → Step p) × Event p => r.policy.probability n h.1 h.2 a)) ∧
  (∀ n ω, let mass := r.policy.probability n (history ω n) (ω n).1
    (∀ a, 0 ≤ mass a ∧ (0 < mass a → admissible (before ω n) a)) ∧ Summable mass ∧ (∑' a, mass a) = 1) ∧
  (∀ᵐ ω ∂r.law, (∀ n, 0 < (ω n).1.1 ∧ admissible (before ω n) (ω n).2) ∧
     ∀ t : ℝ, ∃ n, t < epoch ω n) ∧
  -- For every history cylinder: exponential holding time and competing event
  -- probabilities. This specifies their joint conditional law, including departures at zero count.
  (∀ n (H : Set (Fin n → Step p)), MeasurableSet H → ∀ z : ℝ, 0 ≤ z → ∀ tag : I p × Bool,
    (r.law {ω | history ω n ∈ H ∧ z < (ω n).1.1 ∧ (ω n).1.2 = tag}).toReal =
    ∫ ω in {ω | history ω n ∈ H}, Real.exp (-(totalRate d (after ω n))*z) *
      rate d (after ω n) tag / totalRate d (after ω n) ∂r.law) ∧
  -- The action kernel is conditioned on the complete observed history plus this event.
  (∀ n (H : Set ((Fin n → Step p) × Event p)), MeasurableSet H → ∀ a : Action p,
    (r.law {ω | (history ω n,(ω n).1) ∈ H ∧ (ω n).2 = a}).toReal =
    ∫ ω in {ω | (history ω n,(ω n).1) ∈ H}, r.policy.probability n (history ω n) (ω n).1 a ∂r.law)
def average {p : Parameter} (d : Input p) (r : Run p) (t : ℝ) : ℝ :=
  (∫ ω, ∑' n : Nat, if 0 < epoch ω n ∧ epoch ω n ≤ t then gain d (ω n).2 else 0 ∂r.law)/t

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Run p
  accepts := fun d => 0 < p.types ∧ (∀ i, 0 < d.arrival i ∧ 0 < d.departure i) ∧
    (∀ i j, d.reward i j = d.reward j i)
  feasible := rules
  observe := fun _ r => r.policy
  value := fun d r => sSup {v : ℝ | ∀ ε : ℝ, 0 < ε → ∃ t₀ : ℝ,
    ∀ t : ℝ, t₀ ≤ t → v-ε ≤ average d r t}
  sense := .max
end

end Aliases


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
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := Aliases.model p
open WholeReference Aliases MeasureTheory
open scoped BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000
variable {p : GParam} {n : ℕ}
abbrev Past (p : GParam) (n : ℕ) := Fin n → Step p
abbrev View (p : GParam) (n : ℕ) := Past p n × Event p
abbrev DiscretePast (p : GParam) (n : ℕ) := Fin n → (I p × Bool) × Action p
abbrev Record (p : GParam) (n : ℕ) := (Fin n → ℝ) × DiscretePast p n × (Fin n → Count p)
abbrev Current (p : GParam) (n : ℕ) := Record p n × ℝ × (I p × Bool) × Count p
def tags (h : Past p n) : DiscretePast p n := fun i => ((h i).1.2,(h i).2)
def people (h : DiscretePast p n) : ℕ → Count p
  | 0 => fun _ => 0
  | j+1 => if hj : j < n then
      Aliases.remaining (Aliases.changed (people h j) (h ⟨j,hj⟩).1) (h ⟨j,hj⟩).2
    else people h j
def clock (h : Past p n) (k : ℕ) := ∑ i : Fin n, if i.val < k then (h i).1.1 else 0
def prior (t : Fin n → ℝ) (k : ℕ) := if h : 0 < k ∧ k ≤ n then t ⟨k-1, by omega⟩ else 0
def packed (h : Past p n) : Record p n :=
  (fun i => clock h (i.val+1),tags h,fun i => Aliases.changed (people (tags h) i.val) (h i).1.2)
def unpacked (u : Record p n) : Past p n :=
  fun i => ((u.1 i-prior u.1 i.val,(u.2.1 i).1),(u.2.1 i).2)
def encode (h : View p n) : Current p n :=
  (packed h.1, clock h.1 n + h.2.1, h.2.2, Aliases.changed (people (tags h.1) n) h.2.2)
def decode (u : Current p n) : View p n :=
  (unpacked u.1,u.2.1-prior u.1.1 n,u.2.2.1)

theorem oldClock (h : Past p n) (k : ℕ) (hk : k ≤ n) :
    prior (packed h).1 k = clock h k := by
  cases k with
  | zero => simp [prior,clock]
  | succ k => simp [prior,packed,hk]
theorem nextClock (h : Past p n) (i : Fin n) :
    clock h (i.val+1) = clock h i.val + (h i).1.1 := by
  have q : (h i).1.1 = ∑ j : Fin n, if j = i then (h j).1.1 else 0 := by simp
  unfold clock
  rw [q, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : j = i
  · subst j; simp
  have ne : j.val ≠ i.val := fun k => e (Fin.ext k)
  simp [e,show j.val < i.val + 1 ↔ j.val < i.val by omega]
@[simp] theorem pastLeft (h : Past p n) : unpacked (packed h) = h := by
  funext i
  simp [unpacked,oldClock h _ (le_of_lt i.isLt),show (packed h).1 i = clock h (i.val+1) from rfl,nextClock,tags,show (packed h).2.1 = tags h from rfl]
@[simp] theorem viewLeft (h : View p n) : decode (encode h) = h := by
  simp [decode,encode,oldClock]

theorem peopleHistory (ω : Path p) (n k : ℕ) (hk : k ≤ n) :
    people (tags (Aliases.history ω n)) k = Aliases.after ω k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [people, dif_pos (by omega), ih (by omega),Aliases.afterSucc]
    rfl
def viewAt (ω : Path p) (n : ℕ) : View p n := (Aliases.history ω n,(ω n).1)
@[simp] theorem realCount (ω : Path p) (n : ℕ) :
    (encode (viewAt ω n)).2.2.2 = Aliases.before ω n := by
  simp [encode,viewAt,peopleHistory,Aliases.before]
theorem realClock (ω : Path p) (n : ℕ) :
    (encode (viewAt ω n)).2.1 = Aliases.epoch ω n := by
  simp [encode,viewAt,clock,Aliases.epoch,Aliases.history,Finset.sum_range_succ]
  exact Fin.sum_univ_eq_sum_range (fun k => (ω k).1.1) n

theorem tags_meas : Measurable (@tags p n) :=
  measurable_pi_iff.mpr fun i => (measurable_pi_apply i).fst.snd.prod_mk (measurable_pi_apply i).snd
theorem clock_meas (k : ℕ) : Measurable (fun h : Past p n => clock h k) := by
  unfold clock
  apply Finset.measurable_sum
  intro i _
  by_cases e : i.val < k
  · simp only [e,if_true]; exact (measurable_pi_apply i).fst.fst
  · simp only [e,if_false]; exact measurable_const

theorem prior_meas (k : ℕ) : Measurable (fun t : Fin n → ℝ => prior t k) := by
  unfold prior
  by_cases e : 0 < k ∧ k ≤ n
  · simp only [dif_pos e]; exact measurable_pi_apply _
  · simp only [dif_neg e]; exact measurable_const
theorem packed_meas : Measurable (@packed p n) := by
  have m : Measurable (fun q : DiscretePast p n => fun i : Fin n =>
      Aliases.changed (people q i.val) (q i).1) := measurable_of_countable _
  exact (measurable_pi_iff.mpr fun i : Fin n => clock_meas (i.val+1)).prod_mk (tags_meas.prod_mk (m.comp tags_meas))
theorem unpacked_meas : Measurable (@unpacked p n) := by
  apply measurable_pi_iff.mpr
  intro i
  have m : Measurable (fun u : Record p n => u.2.1 i) := (measurable_pi_apply i).comp measurable_snd.fst
  exact ((((measurable_pi_apply i).comp measurable_fst).sub ((prior_meas i.val).comp measurable_fst)).prod_mk m.fst).prod_mk m.snd
theorem encode_meas : Measurable (@encode p n) := by
  have m : Measurable (fun q : DiscretePast p n × (I p × Bool) =>
      Aliases.changed (people q.1 n) q.2) := measurable_of_countable _
  exact (packed_meas.comp measurable_fst).prod_mk
    (((clock_meas n |>.comp measurable_fst).add measurable_snd.fst).prod_mk
      (measurable_snd.snd.prod_mk (m.comp ((tags_meas.comp measurable_fst).prod_mk measurable_snd.snd))))
theorem decode_meas : Measurable (@decode p n) :=
  (unpacked_meas.comp measurable_fst).prod_mk
    ((measurable_snd.fst.sub ((prior_meas n).comp measurable_fst.fst)).prod_mk measurable_snd.snd.fst)


def supported (v : Count p) (m : Action p → ℝ) : Prop :=
  (∀ a, 0 ≤ m a ∧ (0 < m a → Aliases.admissible v a)) ∧ Summable m ∧ ∑' a, m a = 1
def zeroMass (p : GParam) : Action p → ℝ := fun a => if a = 0 then 1 else 0
theorem zeroSupport (v : Count p) : supported v (zeroMass p) := by
  refine ⟨?_,?_,?_⟩
  · intro a
    by_cases e : a = 0
    · subst a; simp [zeroMass,Aliases.admissible,Aliases.consumed]
    · simp [zeroMass,e]
  · apply summable_of_ne_finset_zero (s := {0})
    intros a h; simp [zeroMass,show a ≠ 0 by simpa using h]
  · simp [zeroMass]
structure PaperRun (p : GParam) where
  policy : (n : ℕ) → Current p n → Action p → ℝ
  law : Measure (Path p)
def compress (r : PaperRun p) : Run p := ⟨⟨fun n h e => r.policy n (encode (h,e))⟩, r.law⟩
def consistent (u : Current p n) := (encode (decode u)).2.2.2 = u.2.2.2
def expand (r : Run p) : PaperRun p :=
  ⟨fun n u a => if consistent u then r.policy.probability n (decode u).1 (decode u).2 a else zeroMass p a, r.law⟩
@[simp] theorem policyLeft (r : Run p) (h : View p n) :
    (expand r).policy n (encode h) = r.policy.probability n h.1 h.2 := by
  funext a; simp [expand,consistent]
@[simp] theorem runLeft (r : Run p) : compress (expand r) = r := by
  cases r with
  | mk b m =>
    cases b with
    | mk f =>
      have h : (compress (expand (Run.mk (Plan.mk f) m))).policy.probability = f := by
        funext n a e; exact policyLeft _ (a,e)
      exact congrArg (fun q => Run.mk (Plan.mk q) m) h
def fillHistory (h : View p n) : Path p :=
  fun i => if e : i < n then h.1 ⟨i,e⟩ else (h.2,0)
theorem fillHistoryView (h : View p n) : viewAt (fillHistory h) n = h := by
  apply Prod.ext
  · funext i
    exact dif_pos i.isLt
  · simp [viewAt,fillHistory]
def rawRules (d : GInput p) (r : PaperRun p) : Prop :=
  IsProbabilityMeasure r.law ∧
  (∀ n a, Measurable (fun h : Current p n => r.policy n h a)) ∧
  (∀ n (h : Current p n), supported h.2.2.2 (r.policy n h)) ∧
  (∀ᵐ ω ∂r.law, (∀ n, 0 < (ω n).1.1 ∧ Aliases.admissible (encode (viewAt ω n)).2.2.2 (ω n).2) ∧
     ∀ t : ℝ, ∃ n, t < (encode (viewAt ω n)).2.1) ∧
  (∀ n (H : Set (Record p n)), MeasurableSet H → ∀ z : ℝ, 0 ≤ z → ∀ tag : I p × Bool,
    (r.law {ω | packed (Aliases.history ω n) ∈ H ∧ z < (ω n).1.1 ∧ (ω n).1.2 = tag}).toReal =
    ∫ ω in {ω | packed (Aliases.history ω n) ∈ H}, Real.exp (-(Aliases.totalRate d (Aliases.after ω n))*z) *
      Aliases.rate d (Aliases.after ω n) tag / Aliases.totalRate d (Aliases.after ω n) ∂r.law) ∧
  (∀ n (H : Set (Current p n)), MeasurableSet H → ∀ a : Action p,
    (r.law {ω | encode (viewAt ω n) ∈ H ∧ (ω n).2 = a}).toReal =
    ∫ ω in {ω | encode (viewAt ω n) ∈ H}, r.policy n (encode (viewAt ω n)) a ∂r.law)


theorem coherentMeas : MeasurableSet {u : Current p n | consistent u} := by
  let s : Set (Count p × Count p) := {x | x.1 = x.2}
  have hs : MeasurableSet s := (Set.to_countable s).measurableSet
  exact (((encode_meas.comp decode_meas).snd.snd.snd).prod_mk measurable_snd.snd.snd) hs

theorem forward (d : GInput p) (r : Run p) (h : Aliases.rules d r) : rawRules d (expand r) := by
  rcases h with ⟨pr,mb,sa,ae,ev,ac⟩
  refine ⟨pr,?_,?_,?_,?_,?_⟩
  · intro n a
    exact Measurable.ite coherentMeas ((mb n a).comp decode_meas) measurable_const
  · intro n u
    by_cases e : consistent u
    · have co := sa n (fillHistory (decode u))
      have ax : supported (Aliases.before (fillHistory (decode u)) n)
        (r.policy.probability n (viewAt (fillHistory (decode u)) n).1 (viewAt (fillHistory (decode u)) n).2) := co
      rw [← realCount,fillHistoryView,show (encode (decode u)).2.2.2 = u.2.2.2 from e] at ax
      simpa only [expand,e,if_true] using ax
    · simpa only [expand,e,if_false] using zeroSupport u.2.2.2
  · simp only [realCount,realClock]; exact ae
  · intro n H hm z hz b
    exact ev n (packed ⁻¹' H) (packed_meas hm) z hz b
  · intro n H hm a
    simp only [policyLeft]
    exact ac n (encode ⁻¹' H) (encode_meas hm) a
theorem backward (d : GInput p) (r : PaperRun p) (h : rawRules d r) : Aliases.rules d (compress r) := by
  rcases h with ⟨pr,mb,sa,ae,ev,ac⟩
  refine ⟨pr,?_,?_,?_,?_,?_⟩
  · intro n a; exact (mb n a).comp encode_meas
  · intro n ω
    have hs := sa n (encode (viewAt ω n))
    rw [realCount] at hs
    exact hs
  · simp only [realCount,realClock] at ae; exact ae
  · intro n H hm z hz b
    have he := ev n (unpacked ⁻¹' H) (unpacked_meas hm) z hz b
    simp only [Set.mem_preimage,pastLeft] at he
    exact he
  · intro n H hm a
    have he := ac n (decode ⁻¹' H) (decode_meas hm) a
    simp only [Set.mem_preimage,viewLeft] at he
    exact he


theorem noEmptyDeparture (d : GInput p) (r : Run p) (h : Aliases.rules d r) :
    ∀ᵐ ω ∂r.law, ∀ n (i : I p), (ω n).1.2 = (i,false) → 1 ≤ Aliases.after ω n i := by
  haveI : IsProbabilityMeasure r.law := h.1
  apply ae_all_iff.mpr
  intro n
  apply ae_all_iff.mpr
  intro i
  let H := {h : Past p n | people (tags h) n i = 0}
  have hm : MeasurableSet H := tags_meas (Set.to_countable {q : DiscretePast p n | people q n i = 0}).measurableSet
  have obs : Measurable (fun ω : Path p => Aliases.history ω n) := measurable_pi_iff.mpr fun j => measurable_pi_apply j.val
  have ev := h.2.2.2.2.1 n H hm 0 le_rfl (i,false)
  have z : (r.law {ω | Aliases.history ω n ∈ H ∧ 0 < (ω n).1.1 ∧ (ω n).1.2 = (i,false)}).toReal = 0 := by
    rw [ev]
    suffices (∫ ω in {ω | Aliases.history ω n ∈ H}, Real.exp (-(Aliases.totalRate d (Aliases.after ω n))*0) *
      Aliases.rate d (Aliases.after ω n) (i,false) / Aliases.totalRate d (Aliases.after ω n) ∂r.law) =
      ∫ _ω in {ω | Aliases.history ω n ∈ H}, (0:ℝ) ∂r.law by simpa using this
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (obs hm)] with ω hw
    have hi : people (tags (Aliases.history ω n)) n i = 0 := hw
    rw [peopleHistory ω n n le_rfl] at hi
    simp [Aliases.rate,hi]
  have hn := ((ENNReal.toReal_eq_zero_iff _).mp z).resolve_right (measure_ne_top _ _)
  filter_upwards [ae_iff.mpr (show r.law {ω | ¬¬(Aliases.history ω n ∈ H ∧ 0 < (ω n).1.1 ∧ (ω n).1.2 = (i,false))} = 0 by simpa using hn), h.2.2.2.1] with ω hw good
  intro tag
  by_contra bad
  apply hw
  refine ⟨?_,(good.1 n).1,tag⟩
  change people (tags (Aliases.history ω n)) n i = 0
  rw [peopleHistory ω n n le_rfl]
  omega


def rawAverage (d : GInput p) (r : PaperRun p) (t : ℝ) :=
  (1/t) * ∫ ω, ∑' n : ℕ,
      if 0 < (encode (viewAt ω n)).2.1 ∧ (encode (viewAt ω n)).2.1 ≤ t
        then Aliases.gain d (ω n).2 else 0 ∂r.law
def raw (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) where
  Raw := fun _ => PaperRun p
  accepts := (gold p).accepts
  feasible := rawRules
  observe := fun _ x => (compress x).policy
  value := fun d x => sSup {v : ℝ | ∀ ε : ℝ, 0 < ε → ∃ t₀ : ℝ, ∀ t : ℝ, t₀ ≤ t → v-ε ≤ rawAverage d x t}
  sense := .max

theorem exactGain (d : GInput p) (x : PaperRun p) :
    (raw p).value d x = (gold p).value d (compress x) := by
  have avg : rawAverage d x = Aliases.average d (compress x) := by
    funext t
    simp only [rawAverage,realClock,Aliases.average,one_mul,div_eq_mul_inv]
    exact mul_comm (t⁻¹ : ℝ) _
  change sSup {v : ℝ | ∀ ε : ℝ, 0 < ε → ∃ t₀ : ℝ, ∀ t : ℝ, t₀ ≤ t → v-ε ≤ rawAverage d x t} = _
  rw [avg]; rfl


-- noise, rates, next_event. At the post-decision stock y, independent
-- waiting clocks race against the next Poisson arrivals. Multiplicities
-- are individual persons still in the queue, never matched persons.
def tails (d : GInput p) (y : Count p) (z : ℝ) (A : Finset (I p)) :=
  ∏ i ∈ A, (Real.exp (-d.arrival i*z)*(Real.exp (-d.departure i*z))^(y i))
theorem survival (d : GInput p) (y : Count p) (z : ℝ) (A : Finset (I p)) :
    tails d y z A = Real.exp (-(∑ i ∈ A, (d.arrival i+d.departure i*(y i:ℝ)))*z) := by
  unfold tails
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, ← Real.exp_nat_mul,
      ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
theorem jointTail (d : GInput p) (y : Count p) (z : ℝ) (i : I p) :
    (∑ _k : Fin (y i), tails d y z Finset.univ * d.departure i / totalRate d y) =
      Real.exp (-(totalRate d y)*z) * rate d y (i,false) / totalRate d y ∧
    tails d y z Finset.univ * d.arrival i / totalRate d y =
      Real.exp (-(totalRate d y)*z) * rate d y (i,true) / totalRate d y := by
  rw [survival]
  simp only [totalRate,rate,Bool.false_eq_true,if_false,if_true,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  constructor <;> ring
-- Exact transfer of the calendar-time liminf, not a finite-run estimator.
theorem noGap (d : GInput p) (b : ℝ) :
    (∃ x, (gold p).feasible d x ∧ b ≤ (gold p).value d x) ↔
    ∃ y, (raw p).feasible d y ∧ b ≤ (raw p).value d y := by
  constructor
  · rintro ⟨x,h,hb⟩
    refine ⟨expand x, forward d x h, ?_⟩
    rw [exactGain,runLeft]
    exact hb
  · rintro ⟨y,h,hb⟩
    exact ⟨compress y,backward d y h,hb.trans_eq (exactGain d y)⟩



end

namespace Calendar
noncomputable section
open WholeReference Aliases MeasureTheory Filter
open scoped BigOperators
variable {p : GParam}
def arrivals (ω : Path p) (n : ℕ) :=
  ∑ j ∈ Finset.range n, if (ω j).1.2.2 then (1:ℕ) else 0
theorem census (ω : Path p) (h : ∀ n i, (ω n).1.2=(i,false) → 1≤after ω n i)
    (n : ℕ) : n + (∑ i, after ω n i) ≤ 2*arrivals ω n := by
  induction n with
  | zero => simp [afterZero,arrivals]
  | succ n ih =>
    have step : (∑ i, after ω (n+1) i) ≤ ∑ i, changed (after ω n) (ω n).1.2 i := by
      apply Finset.sum_le_sum
      intro i _
      rw [afterSucc]
      exact Nat.sub_le _ _
    obtain ⟨i,b,e⟩ : ∃ i b, (ω n).1.2=(i,b) :=
      ⟨(ω n).1.2.1,(ω n).1.2.2,rfl⟩
    rw [e] at step
    have eq : arrivals ω (n+1)=arrivals ω n+(if b then 1 else 0) := by
      simp only [arrivals, Finset.sum_range_succ,e]
    rw [eq]
    cases b with
    | true =>
      have add : (∑ j, changed (after ω n) (i,true) j)=(∑ j, after ω n j)+1 := by
        have a (j) : changed (after ω n) (i,true) j = after ω n j + (if i=j then 1 else 0) := by
          by_cases hj : i=j <;> simp [changed,hj]
        simp [a,Finset.sum_add_distrib]
      rw [add] at step
      simp only [if_true]
      omega
    | false =>
      have sub : (∑ j, changed (after ω n) (i,false) j)+1=∑ j, after ω n j := by
        have a (j) : after ω n j = changed (after ω n) (i,false) j + (if i=j then 1 else 0) := by
          by_cases hj : i=j
          · subst j
            have hh := h n i e
            simp [changed]
            <;> omega
          · simp [changed,hj]
        have sm : (∑ j, after ω n j) = ∑ j, (changed (after ω n) (i,false) j + (if i=j then 1 else 0)) :=
          Finset.sum_congr rfl (fun j _ => a j)
        simpa [Finset.sum_add_distrib] using sm.symm
      simp only [Bool.false_eq_true,if_false]
      omega
theorem almostSureCensus (d : GInput p) (r : Run p) (h : rules d r) :
    ∀ᵐ ω ∂ r.law, ∀ n, n + (∑ i, after ω n i) ≤ 2*arrivals ω n := by
  filter_upwards [noEmptyDeparture d r h] with ω hw
  exact census ω hw

end
end Calendar

namespace Calendar
open WholeReference Aliases Filter MeasureTheory
noncomputable section
variable {p : GParam}
-- A i T are the realised (finite integer) external arrival counts.
def arrivalBound (ω : Path p) (A : I p → ℝ → ℕ) :=
  ∀ T n, epoch ω n ≤ T → arrivals ω (n+1) ≤ ∑ i, A i T
theorem escape (ω : Path p) (A : I p → ℝ → ℕ) (ha : arrivalBound ω A)
    (legal : ∀ n i, (ω n).1.2=(i,false) → 1≤after ω n i) :
    (∀ T n, epoch ω n≤T → n+1≤2*∑ i, A i T) ∧ Tendsto (epoch ω) atTop atTop := by
  have bound (T : ℝ) (n : ℕ) (h : epoch ω n≤T) : n+1≤2*∑ i, A i T := by
    have f := census ω legal (n+1)
    have e := ha T n h
    omega
  refine ⟨bound,tendsto_atTop.2 fun T => ?_⟩
  filter_upwards [eventually_ge_atTop (2*∑ i, A i T)] with n hn
  exact le_of_not_gt fun lt => by have := bound T n lt.le; omega
def earned (d : GInput p) (ω : Path p) (T : ℝ) (n : ℕ) :=
  if 0<epoch ω n ∧ epoch ω n ≤ T then gain d (ω n).2 else 0
theorem finiteEarnings (d : GInput p) (ω : Path p) (A : I p → ℝ → ℕ)
    (ha : arrivalBound ω A) (legal : ∀ n i, (ω n).1.2=(i,false) → 1≤after ω n i) (T : ℝ) :
    (∑' n, earned d ω T n) = ∑ n ∈ Finset.range (2*∑ i, A i T), earned d ω T n := by
  apply tsum_eq_sum
  intro n hn
  simp only [Finset.mem_range] at hn
  apply if_neg
  intro h
  exact hn ((escape ω A ha legal).1 T n h.2)
theorem sameStream (d : GInput p) (P : Measure (Path p)) (π : Plan p) (v : ℝ) :
    (∃ r : Run p, rules d r ∧ r.law=P ∧ r.policy=π ∧ (gold p).value d r=v) ↔
    ∃ x : PaperRun p, rawRules d x ∧ x.law=P ∧
      (∀ n h e, x.policy n (encode (h,e))=π.probability n h e) ∧ (raw p).value d x=v := by
  constructor
  · rintro ⟨r,hr,rfl,rfl,rfl⟩
    exact ⟨expand r,forward d r hr,rfl,fun n h e => policyLeft r (h,e),by rw [exactGain,runLeft]⟩
  · rintro ⟨x,hx,rfl,h,rfl⟩
    refine ⟨compress x,backward d x hx,rfl,?_,(exactGain d x).symm⟩
    cases π with
    | mk f =>
      exact congrArg Plan.mk (funext fun n => funext fun a => funext fun b => h n a b)



end
end Calendar


namespace Calendar
open WholeReference Aliases MeasureTheory
noncomputable section
variable {p : GParam}
-- Independent Poisson arrivals: zero arrivals over a window. Each waiting
-- person has an age; divide the full survival tail by survival to this age.
def residual (μ age z : ℝ) := Real.exp (-μ * (age+z)) / Real.exp (-μ * age)
def silence (d : GInput p) (y : Count p) (age : (i : I p) → Fin (y i) → ℝ) (z : ℝ) :=
  ∏ i, (Real.exp (-d.arrival i*z) *
    ∏ k : Fin (y i), residual (d.departure i) (age i k) z)
theorem independentSilence (d : GInput p) (y : Count p) (age : (i : I p) → Fin (y i) → ℝ) (z : ℝ) :
    silence d y age z = Real.exp (-(totalRate d y)*z) := by
  have e (μ a : ℝ) : residual μ a z = Real.exp (-μ*z) := by
    rw [residual, ← Real.exp_sub]
    congr 1
    ring
  rw [← show tails d y z Finset.univ = Real.exp (-(totalRate d y)*z) from survival d y z _]
  simp [silence,tails,e]
def clockTail (d : GInput p) (y : Count p) (age : (i : I p) → Fin (y i) → ℝ)
    (z : ℝ) (tag : I p × Bool) :=
  if tag.2 then silence d y age z * d.arrival tag.1 / totalRate d y
  else ∑ _k : Fin (y tag.1), silence d y age z * d.departure tag.1 / totalRate d y
theorem fullCalendar (d : GInput p) (P : Measure (Path p)) (π : Plan p) (v : ℝ) :
    (∃ r : Run p, rules d r ∧ r.law=P ∧ r.policy=π ∧ (gold p).value d r=v) ↔
    (∃ x : PaperRun p, rawRules d x ∧ x.law=P ∧
      (∀ n h e, x.policy n (encode (h,e))=π.probability n h e) ∧ (raw p).value d x=v) ∧
    ∀ n (H : Set (Fin n → Step p)), MeasurableSet H → ∀ z : ℝ, 0 ≤ z →
      ∀ tag : I p × Bool, ∀ age : (ω : Path p) → (i : I p) → Fin (after ω n i) → ℝ,
      (P {ω | history ω n ∈ H ∧ z < (ω n).1.1 ∧ (ω n).1.2 = tag}).toReal =
        ∫ ω in {ω | history ω n ∈ H}, clockTail d (after ω n) (age ω) z tag ∂P := by
  refine ⟨fun h => ⟨(sameStream d P π v).mp h,?_⟩,fun h => (sameStream d P π v).mpr h.1⟩
  obtain ⟨r,hr,rfl,_,_⟩ := h
  intro n H hH z hz tag age
  rw [hr.2.2.2.2.1 n H hH z hz tag]
  apply integral_congr_ae
  filter_upwards with ω
  rcases tag with ⟨i,b⟩
  cases b <;> simp [clockTail,independentSilence,rate] <;> ring


end
end Calendar

set_option maxHeartbeats 3500000
set_option maxRecDepth 12000
open WholeReference
theorem original (p : GParam) : gold p = _root_.WholeReference.model p := rfl
theorem transport (p : GParam) : PlanGraph.Equivalent (_root_.WholeReference.model p) (raw p) := by
  rw [← original p]

  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x hx
    refine ⟨expand x,forward d x hx,?_,?_⟩
    · change (compress (expand x)).policy = x.policy
      rw [runLeft]
    · rw [exactGain,runLeft]
  · intro d hd y hy
    exact ⟨compress y,backward d y hy,rfl,(exactGain d y).symm⟩

/-- Transfer through the paper formulation. No submitted domain hypothesis
is used. Every required map, public observation and cost is proved on the
reference domain, including suboptimal decisions. -/
theorem throughPaper (p : GParam) (m : ModelJudge.Model (GInput p) (GPlan p) (GValue p))
    (hs : (raw p).sense = m.sense)
    (h : PlanGraph.TransfersOn (raw p).accepts (raw p) m)
    (k : PlanGraph.TransfersOn (raw p).accepts m (raw p)) :
    PlanGraph.Equivalent (_root_.WholeReference.model p) m := by
  have a := transport p
  have b := PlanGraph.equivalentOfTransfers hs h k
  refine ⟨a.1.trans b.1, ?_⟩
  intro d hd y z
  have ha : (gold p).accepts d := by rw [original]; exact hd
  exact (a.2 d hd y z).trans (b.2 d ha y z)
end ViaP0059
#print axioms ViaP0059.survival
#print axioms ViaP0059.jointTail
#print axioms ViaP0059.noGap
#print axioms ViaP0059.Calendar.almostSureCensus
#print axioms ViaP0059.Calendar.escape
#print axioms ViaP0059.Calendar.finiteEarnings
#print axioms ViaP0059.Calendar.sameStream
#print axioms ViaP0059.Calendar.independentSilence
#print axioms ViaP0059.Calendar.fullCalendar
#print axioms ViaP0059.original
#print axioms ViaP0059.transport
#print axioms ViaP0059.throughPaper
