import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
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
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
-- import Mathlib.MeasureTheory.Integral.SetIntegral
-- import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
namespace InitialTime
variable {p : GParam}
structure Laws (d : GInput p) : Prop where
  mono : ∀ {e f}, d.almostSure e → (∀ w, e w → f w) → d.almostSure f
  both : ∀ {e f}, d.almostSure e → d.almostSure f → d.almostSure (fun w => e w ∧ f w)
  zero : ∀ f, d.integral 0 f = 0
  originA : ∀ i, d.almostSure (fun w => d.clockA w i 0 = 0)
  originS : ∀ i, d.almostSure (fun w => d.clockS w i 0 = 0)
  originH : ∀ i, d.almostSure (fun w => d.clockH w i 0 = 0)

open MeasureTheory

abbrev Clock (p : GParam) := p.World → Fin p.nClassIdx → ℝ → ℝ

/-- Clocks represent elapsed counts. Values on a common null set are free.
    The independent-Poisson predicate is still checked on the decoded clocks. -/
structure Data (p : GParam) [MeasurableSpace p.World] where
  raw : GInput p
  law : Measure p.World
  probability : IsProbabilityMeasure law
  exceptional : Set p.World
  null : law exceptional = 0

variable [MeasurableSpace p.World]

def elapsed (a : Data p) (c : Clock p) : Clock p :=
  fun w i t => if w ∈ a.exceptional then c w i t else c w i t - c w i 0

theorem elapsed_fixed (a : Data p) (c : Clock p)
    (start : ∀ w, w ∉ a.exceptional → ∀ i, c w i 0 = 0) : elapsed a c = c := by
  funext w i t
  by_cases h : w ∈ a.exceptional
  · simp only [elapsed,if_pos h]
  · simp only [elapsed,if_neg h,start w h i,sub_zero]

theorem origin (a : Data p) (c : Clock p) (i : Fin p.nClassIdx) :
    ∀ᵐ w ∂a.law, elapsed a c w i 0 = 0 := by
  refine (measure_zero_iff_ae_nmem.mp a.null).mono ?_
  intro w hw
  simp only [elapsed,if_neg hw,sub_self]

def decode (a : Data p) : GInput p :=
  { a.raw with
    clockA := elapsed a a.raw.clockA
    clockS := elapsed a a.raw.clockS
    clockH := elapsed a a.raw.clockH
    integral := fun t f =>
      if t < 0 then a.raw.integral t f else ∫ u in Set.Ioc (0 : ℝ) t, f u
    almostSure := fun e => ∀ᵐ w ∂a.law, e w }

def interpret (p : GParam) [MeasurableSpace p.World]
    (m : ModelJudge.Model (GInput p) (GPlan p) (GValue p)) :
    ModelJudge.Model (Data p) (GPlan p) (GValue p) where
  Raw := fun a => m.Raw (decode a)
  accepts := fun a => m.accepts (decode a)
  feasible := fun a => m.feasible (decode a)
  observe := fun a => m.observe (decode a)
  value := fun a => m.value (decode a)
  sense := m.sense

theorem derived (a : Data p) : Laws (decode a) := by
  constructor
  · intro e f h he
    exact Filter.Eventually.mono (show ∀ᵐ w ∂a.law, e w from h) he
  · intro e f he hf
    exact Filter.Eventually.and (show ∀ᵐ w ∂a.law, e w from he)
      (show ∀ᵐ w ∂a.law, f w from hf)
  · intro f
    simp only [decode,lt_self_iff_false,if_false,Set.Ioc_self,integral_empty]
  · exact origin a a.raw.clockA
  · exact origin a a.raw.clockS
  · exact origin a a.raw.clockH

/-- Recover the simultaneous zero event from individual clock origins.
    No restriction on event values along exceptional paths. -/
theorem simultaneous (d : GInput p) (L : Laws d)
    (e : p.World → Prop) (sure : d.almostSure e) :
    d.almostSure (fun w => ∀ i, d.clockA w i 0 = 0 ∧ d.clockS w i 0 = 0 ∧ d.clockH w i 0 = 0) := by
  let P := fun w i => d.clockA w i 0 = 0 ∧ d.clockS w i 0 = 0 ∧ d.clockH w i 0 = 0
  have aux : ∀ s : Finset (Fin p.nClassIdx), d.almostSure (fun w => ∀ i ∈ s, P w i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact L.mono sure (fun _ _ i hi => (Finset.not_mem_empty i hi).elim)
    | @insert i s _ ih =>
      have h := L.both (L.originA i) (L.both (L.originS i) (L.originH i))
      refine L.mono (L.both h ih) ?_
      rintro w ⟨hi,hs⟩ j hj
      rcases Finset.mem_insert.mp hj with h'|h'
      · subst j
        exact hi
      · exact hs j h'
  exact L.mono (aux Finset.univ) (fun w h i => h i (Finset.mem_univ i))

theorem clear (n m : Nat) (group : Fin n → Fin m) (x : Fin n → ℝ) (q : Fin m → ℝ)
    (pos : ∀ i, x i ≥ 0)
    (rows : ∀ j, q j = 0 - ∑ i, (if group i = j then x i else 0) ∧ q j ≥ 0) :
    (∀ j, q j = 0) ∧ ∀ i, x i = 0 := by
  have h (j : Fin m) (i : Fin n) : 0 ≤ (if group i = j then x i else 0) := by
    split <;> first | exact pos _ | exact le_refl _
  have s (j) := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => h j i)
  constructor
  · intro j
    obtain ⟨e,g⟩ := rows j
    linarith [s j]
  · intro i
    have hl := Finset.single_le_sum (s:=Finset.univ) (f:=fun k => if group k = group i then x k else 0)
      (fun k _ => h (group i) k) (Finset.mem_univ i)
    change (if group i = group i then x i else 0) ≤ ∑ k, (if group k = group i then x k else 0) at hl
    rw [if_pos rfl] at hl
    obtain ⟨e,g⟩ := rows (group i)
    linarith [pos i]

theorem feasibility (d : GInput p) (L : Laws d) (hd : (gold p).accepts d) (x : GPlan p) :
    (gold p).feasible d x ↔ (submitted p).feasible d x := by
  constructor
  · rintro ⟨staff,path,obs,h⟩
    refine ⟨staff,L.mono (L.both path h) ?_,obs,L.mono h ?_,L.mono h ?_,L.mono (L.both h (simultaneous d L _ h)) ?_⟩
    · rintro w ⟨a,b⟩ j
      exact ⟨(a j).1,(a j).2,fun t ht => (b t ht).1 j⟩
    · exact fun w hw t ht => (hw t ht).2.1
    · intro w hw t ht i
      obtain ⟨a,b,c⟩ := (hw t ht).2.2 i
      exact ⟨a,c,b⟩
    · rintro w ⟨hw,zero⟩
      have init := hw 0 ⟨le_rfl,hd.1.1⟩
      have cs := init.2.2
      have zz (i) := (zero i).1
      have zs (i) := (zero i).2.1
      have zh (i) := (zero i).2.2
      simp only [L.zero,zz,zs,zh,sub_zero] at cs ⊢
      have z := clear _ _ d.classOf (x.allocation w 0) (fun j => d.queueOf x.allocation w j 0)
        init.1 (fun i => (cs i).2)
      simp only [z.1,z.2,and_self]
      exact ⟨fun _ => trivial, fun _ => trivial⟩
  · rintro ⟨staff,path,obs,cap,h,_⟩
    refine ⟨staff,L.mono path (fun w hw i => ⟨(hw i).1,(hw i).2.1⟩),obs,
        L.mono (L.both path (L.both cap h)) ?_⟩
    rintro w ⟨hw,hc,hq⟩ t ht
    refine ⟨fun j => (hw j).2.2 t ht,hc t ht,?_⟩
    intro i
    obtain ⟨a,b,c⟩ := hq t ht i
    exact ⟨a,c,b⟩
end InitialTime

open InitialTime

theorem effective (p : GParam) [MeasurableSpace p.World] : PlanGraph.Equivalent
    (interpret p (gold p)) (interpret p (submitted p)) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro a h x hx
    exact ⟨x,(feasibility (decode a) (derived a) h x).mp hx,rfl,rfl⟩
  · intro a h x hx
    exact ⟨x,(feasibility (decode a) (derived a) h x).mpr hx,rfl,rfl⟩
example (p : GParam) [MeasurableSpace p.World] : PlanGraph.Equivalent
    (interpret p (gold p)) (interpret p (submitted p)) := effective p

end
#print axioms effective

#check effective
