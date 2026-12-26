import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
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
namespace ShipmentPaths
variable {p : GParam}
/-- Arbitrary nonnegative order stream; no target condition enters here. -/
abbrev Orders (p : GParam) := ℝ → p.Omega → Nat → {u : ℝ // 0 ≤ u}
def receive (d : GInput p) (orders : Orders p) (z : ℝ) (w : p.Omega) (n : Nat) :=
  if n < d.lead then (0:ℝ) else (orders z w (n-d.lead)).val
def inventory (d : GInput p) (orders : Orders p) (z : ℝ) (w : p.Omega) : Nat → ℝ
  | 0 => 0
  | n+1 => max (inventory d orders z w n - d.demand w n) 0 + receive d orders z w (n+1)

/-- A physical input realizes a delayed order stream and the resulting
    inventory. Neither a decision rule nor any support restriction is assumed. -/
structure Generated (d : GInput p) : Prop where
  paths : ∃ orders : Orders p, ∀ z, 0 ≤ z → ∀ w n,
    d.arrival z w n = receive d orders z w n ∧ d.stock z w n = inventory d orders z w n
  mono : ∀ e f, d.almostSure e → (∀ w, e w → f w) → d.almostSure f
  countable : ∀ e : Nat → p.Omega → Prop, (∀ n, d.almostSure (e n)) →
    d.almostSure (fun w => ∀ n, e n w)


open MeasureTheory

/-- Physical inputs retain arbitrary demand, conditional expectation and cost
    primitives. There is an unrestricted nonnegative delayed order stream for
    every target. Whether it satisfies the target rule remains to be checked. -/
structure Data (p : GParam) [MeasurableSpace p.Omega] where
  raw : GInput p
  orders : Orders p
  law : Measure p.Omega
  probability : IsProbabilityMeasure law

variable [MeasurableSpace p.Omega]

def decode (a : Data p) : GInput p :=
  { a.raw with
    arrival := receive a.raw a.orders
    stock := inventory a.raw a.orders
    almostSure := fun e => ∀ᵐ w ∂a.law, e w }

/-- The two models are evaluated on the same decoded physical instance. -/
def interpret (p : GParam) [MeasurableSpace p.Omega]
    (m : ModelJudge.Model (GInput p) (GPlan p) (GValue p)) :
    ModelJudge.Model (Data p) (GPlan p) (GValue p) where
  Raw := fun a => m.Raw (decode a)
  accepts := fun a => m.accepts (decode a)
  feasible := fun a => m.feasible (decode a)
  observe := fun a => m.observe (decode a)
  value := fun a => m.value (decode a)
  sense := m.sense

theorem generated (a : Data p) : Generated (decode a) := by
  constructor
  · refine ⟨a.orders, ?_⟩
    intro z _ w n
    refine ⟨rfl, ?_⟩
    change inventory a.raw a.orders z w n = inventory (decode a) a.orders z w n
    induction n with
    | zero => rfl
    | succ n ih => rw [inventory,inventory,ih] <;> rfl
  · intro e f h he
    exact Filter.Eventually.mono (show ∀ᵐ w ∂a.law, e w from h) he
  · intro e h
    exact (ae_all_iff (μ := a.law) (p := fun w n => e n w)).mpr h

theorem arrival_nonneg (d : GInput p) (o : Orders p) (z : ℝ) (w : p.Omega) (n : Nat) :
    0 ≤ receive d o z w n := by
  unfold receive
  split
  · exact le_rfl
  · exact (o _ _ _).property
theorem stock_nonneg (d : GInput p) (o : Orders p) (z : ℝ) (w : p.Omega) (n : Nat) :
    0 ≤ inventory d o z w n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact add_nonneg (le_max_right _ _) (arrival_nonneg _ _ _ _ _)

theorem prefixCost (d : GInput p) (hd : (gold p).accepts d) (f : Nat → ℝ) (n : Nat) :
    d.prefixSum n f = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simpa using (hd.2.2.2.2.2 f).1
  | succ n ih =>
    rw [(hd.2.2.2.2.2 f).2 n,ih,Fin.sum_univ_castSucc]
    <;> rfl

theorem cost (d : GInput p) (hd : (gold p).accepts d) (x : GPlan p) :
    (gold p).value d x = (submitted p).value d x := by
  simp only [gold,WholeReference.model,submitted,prefixCost d hd]
  <;> rfl

theorem pipeline (n t : Nat) : (n+1)+t = n+t.succ := by omega

theorem feas (d : GInput p) (L : Generated d) (x : GPlan p) :
    (gold p).feasible d x ↔ (submitted p).feasible d x := by
  simp only [gold,WholeReference.model,submitted,pipeline]
  constructor
  · rintro ⟨h,E⟩
    obtain ⟨o,ho⟩ := L.paths
    have path := ho x.target h
    refine ⟨h,?_,?_,?_⟩
    · intro w
      refine ⟨(path w 0).2,?_⟩
      intro t
      rw [(path w _).1,receive,if_pos t.isLt]
    · intro w n
      rw [(path w _).2, (path w n).2, (path w _).1, (path w n).1]
      exact ⟨rfl,stock_nonneg _ _ _ _ _,arrival_nonneg _ _ _ _ _⟩
    · exact fun n => L.mono _ _ E (fun w hw => (hw.2 n).2.2.2.2)
  · rintro ⟨h,start,step,rec⟩
    refine ⟨h,L.mono _ _ (L.countable _ rec) ?_⟩
    intro w hw
    refine ⟨(start w).1,?_⟩
    intro n
    exact ⟨fun hn => (start w).2 ⟨n,hn⟩,(step w n).2.1,(step w n).2.2,(step w n).1,hw n⟩
end ShipmentPaths

open ShipmentPaths

theorem effective (p : GParam) [MeasurableSpace p.Omega] : PlanGraph.Equivalent
    (interpret p (gold p)) (interpret p (submitted p)) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro a h x hx
    exact ⟨x,(feas (decode a) (generated a) x).mp hx,rfl,(cost (decode a) h x).symm⟩
  · intro a h x hx
    exact ⟨x,(feas (decode a) (generated a) x).mpr hx,rfl,cost (decode a) h x⟩
example (p : GParam) [MeasurableSpace p.Omega] : PlanGraph.Equivalent
    (interpret p (gold p)) (interpret p (submitted p)) := effective p

end
#print axioms effective

#check effective
