import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Integral.Bochner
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
-- import Mathlib.MeasureTheory.Integral.Bochner
namespace CensoredSales
variable {p : GParam}
abbrev Order (p : GParam) := p.Hist → Fin p.nStore → ℝ

/-- The observed history is generated for every demand path. This kernel
    has no sign or capacity checks and accepts arbitrary real shipments. -/
def trace (d : GInput p) (s : Order p) (w : p.Omega) : Nat → p.Hist
  | 0 => d.initial
  | n+1 =>
    if h : n < p.nPeriod then
      let u := trace d s w n
      d.advance u (s u) (fun i => min (d.opening u i + s u i) (d.demand w ⟨n,h⟩ i))
    else d.initial

structure Generated (d : GInput p) : Prop where
  histories : ∀ s w n, n ≤ p.nPeriod → d.history s w n = trace d s w n
  balance : ∀ u a sold i,
    d.opening (d.advance u a sold) i = d.opening u i + a i - sold i
  mono : ∀ s e f, d.almostSure s e → (∀ w, e w → f w) → d.almostSure s f

open MeasureTheory

abbrev Stock (p : GParam) := Fin p.nStore → ℝ
abbrev Journal (p : GParam) := List (Stock p × Stock p)

/-- The log is in reverse chronological order. It only records shipments
    and censored sales. The two maps allow any lossless coding of this log.
    No equality about the output of either model is an input. -/
structure Data (p : GParam) [MeasurableSpace p.Omega] where
  raw : GInput p
  initialStock : Stock p
  record : Journal p → p.Hist
  read : p.Hist → Journal p
  roundtrip : Function.LeftInverse read record
  law : Measure p.Omega
  probability : IsProbabilityMeasure law

variable [MeasurableSpace p.Omega]

def carry (opening : Stock p) : Journal p → Stock p
  | [] => opening
  | (a,sold) :: rest => fun i => carry opening rest i + a i - sold i

def base (a : Data p) : GInput p :=
  { a.raw with
    initial := a.record []
    advance := fun u q y => a.record ((q,y) :: a.read u)
    opening := fun u => carry (p:=p) a.initialStock (a.read u)
    almostSure := fun _ e => ∀ᵐ w ∂a.law, e w }

def decode (a : Data p) : GInput p :=
  { base a with history := trace (base a) }

def interpret (p : GParam) [MeasurableSpace p.Omega]
    (m : ModelJudge.Model (GInput p) (GPlan p) (GValue p)) :
    ModelJudge.Model (Data p) (GPlan p) (GValue p) where
  Raw := fun a => m.Raw (decode a)
  accepts := fun a => m.accepts (decode a)
  feasible := fun a => m.feasible (decode a)
  observe := fun a => m.observe (decode a)
  value := fun a => m.value (decode a)
  sense := m.sense

theorem initial_stock (a : Data p) :
    (decode a).opening (decode a).initial = a.initialStock := by
  change carry (p:=p) a.initialStock (a.read (a.record [])) = _
  rw [a.roundtrip []] <;> rfl

theorem generated (a : Data p) : Generated (decode a) := by
  constructor
  · intro s w n hn
    change trace (base a) s w n = trace (decode a) s w n
    induction n with
    | zero => rfl
    | succ n ih =>
      have ht : n < p.nPeriod := Nat.lt_of_succ_le hn
      rw [trace,trace,dif_pos ht,dif_pos ht,ih (Nat.le_of_succ_le hn)] <;> rfl
  · intro u q y i
    change carry (p:=p) a.initialStock (a.read (a.record ((q,y) :: a.read u))) i = _
    rw [a.roundtrip _] <;> rfl
  · intro s e f h he
    exact Filter.Eventually.mono (show ∀ᵐ w ∂a.law, e w from h) he

theorem start (d : GInput p) (L : Generated d) (s : Order p) (w : p.Omega) :
    d.history s w 0 = d.initial := L.histories s w 0 (Nat.zero_le _)

theorem step (d : GInput p) (L : Generated d) (s : Order p) (w : p.Omega)
    (t : Fin p.nPeriod) :
    d.history s w (t.val + 1) = d.advance (d.history s w t.val) (s (d.history s w t.val))
      (fun i => min (d.opening (d.history s w t.val) i + s (d.history s w t.val) i)
        (d.demand w t i)) := by
  rw [L.histories _ _ _ t.isLt, L.histories _ _ _ (Nat.le_of_lt t.isLt)]
  simp only [trace, dif_pos t.isLt]

theorem sold (d : GInput p) (L : Generated d) (s : Order p) (w : p.Omega)
    (t : Fin p.nPeriod) (i : Fin p.nStore) :
    d.opening (d.history s w (t.val + 1)) i =
      max (d.opening (d.history s w t.val) i + s (d.history s w t.val) i - d.demand w t i) 0 := by
  rw [step d L s w t, L.balance]
  generalize d.opening (d.history s w t.val) i + s (d.history s w t.val) i = a
  rcases le_total a (d.demand w t i) with h|h
  · rw [min_eq_left h, sub_self, max_eq_right (sub_nonpos.mpr h)]
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]

theorem feas (d : GInput p) (L : Generated d) (x : GPlan p) :
    (gold p).feasible d x ↔ (submitted p).feasible d x := by
  simp only [gold, WholeReference.model, submitted]
  constructor
  · intro h
    refine ⟨start d L x.ship, step d L x.ship, sold d L x.ship, L.mono _ _ _ h ?_⟩
    exact fun w hw => ⟨fun t i => (((hw.2.2 t).2 i).1), hw.2.1⟩
  · rintro ⟨init, update, sales, cap⟩
    refine L.mono _ _ _ cap ?_
    exact fun w hw => ⟨init w,hw.2,fun t => ⟨update w t,fun i => ⟨hw.1 t i,sales w t i⟩⟩⟩
theorem cost (d : GInput p) (x : GPlan p) :
    (gold p).value d x = (submitted p).value d x := by
  simp only [gold, WholeReference.model, submitted]
  exact add_comm _ _
end CensoredSales

open CensoredSales

theorem effective (p : GParam) [MeasurableSpace p.Omega] : PlanGraph.Equivalent
    (interpret p (gold p)) (interpret p (submitted p)) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro a _ x hx
    exact ⟨x,(feas (decode a) (generated a) x).mp hx,rfl,(cost (decode a) x).symm⟩
  · intro a _ x hx
    exact ⟨x,(feas (decode a) (generated a) x).mpr hx,rfl,cost (decode a) x⟩
example (p : GParam) [MeasurableSpace p.Omega] : PlanGraph.Equivalent
    (interpret p (gold p)) (interpret p (submitted p)) := effective p

end
#print axioms effective

#check effective
