import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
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
namespace Refuel
open WholeReference
variable {p : GParam}
def decode (d : GInput p) (x : GPlan p) : GPlan p :=
  (submitted p).observe d x
abbrev state (d : GInput p) (i : Nat) (q v : ℝ) :=
  (d.lowerPrice i ≤ q ∧ q ≤ d.upperPrice i) ∧ 0 ≤ v ∧ v ≤ d.capacity
def fuel (d : GInput p) (x : GPlan p) (w : p.World) :=
  d.iterateFuel d.initialFuel (fun i v => (v + x.purchase i (d.price w i) v) - d.use w i)
theorem decoded (d : GInput p) (x : GPlan p) (i : Nat) (q v : ℝ)
    (hi : i+1 < p.nPort) (hv : state d i q v) :
    (decode d x).purchase i q v = x.purchase i q v := by
  exact if_pos ⟨hi,hv⟩
theorem inverse (d : GInput p) (x : GPlan p) (hx : (gold p).feasible d x) :
    decode d x = x := by
  have hz := hx.2.1
  cases x with
  | mk f =>
    unfold decode
    simp only [submitted]
    apply congrArg Plan.mk
    funext i q v
    split
    · rfl
    · rename_i h
      symm
      apply hz
      by_contra hc
      apply h
      refine ⟨lt_of_not_ge (fun k => hc (.inl k)),
        Classical.byContradiction (fun k => hc (.inr (.inl k))),?_,?_⟩
      · exact le_of_not_gt (fun k => hc (.inr (.inr (.inl k))))
      · exact le_of_not_gt (fun k => hc (.inr (.inr (.inr k))))
theorem toSubmitted (d : GInput p) (x : GPlan p) (hx : (gold p).feasible d x) :
    (submitted p).feasible d x := by
  constructor
  · intro i hi
    change d.measurablePurchase ((decode d x).purchase i)
    rw [inverse d x hx]
    exact (hx.1 ⟨i,by omega⟩ hi).1
  · intro i hi
    exact (hx.1 ⟨i,by omega⟩ hi).2
def support (d : GInput p) (w : p.World) :=
    d.price w 0 = d.firstPrice ∧ ∀ i : Fin p.nPort,
    (d.lowerPrice i.val ≤ d.price w i.val ∧ d.price w i.val ≤ d.upperPrice i.val) ∧
    (i.val+1 < p.nPort → d.minUse i.val ≤ d.use w i.val ∧ d.use w i.val ≤ d.maxUse i.val)
def stable (d : GInput p) :=
    ∀ F : p.World → Prop, (∀ w, support d w → F w) →
      d.almostSureAt d.firstPrice d.initialFuel F
theorem inBounds (d : GInput p) (hd : (gold p).accepts d) (x : GPlan p)
    (hx : (submitted p).feasible d x)
    (w : p.World) (hw : support d w) (i : Nat) (hi : i < p.nPort) :
    state d i (d.price w i) (fuel d (decode d x) w i) := by
  induction i with
  | zero =>
    unfold fuel
    rw [(hd.2.2.1 _).1]
    exact ⟨(hw.2 ⟨0,hi⟩).1,hd.1.2.2.1,hd.1.2.2.2.1⟩
  | succ i ih =>
    let t := fuel d (decode d x) w i
    have hi' : i < p.nPort := Nat.lt_of_succ_lt hi
    have hv : state d i (d.price w i) t := ih hi'
    refine ⟨(hw.2 ⟨i+1,hi⟩).1,?_⟩
    have hb : max 0 (d.maxUse i-t) ≤ x.purchase i (d.price w i) t ∧ x.purchase i (d.price w i) t ≤ d.capacity-t :=
      hx.2 i hi _ _ hv
    have hu : d.minUse i ≤ d.use w i ∧ d.use w i ≤ d.maxUse i := (hw.2 ⟨i,hi'⟩).2 hi
    have low : 0 ≤ d.minUse i := (hd.2.2.2.1 ⟨i,hi'⟩ hi).1
    have hl := (le_max_right _ _).trans hb.1
    unfold fuel
    rw [(hd.2.2.1 _).2 i]
    change 0 ≤ t + (decode d x).purchase i (d.price w i) t - d.use w i ∧
      t + (decode d x).purchase i (d.price w i) t - d.use w i ≤ d.capacity
    rw [decoded d x _ _ _ hi hv]
    change 0 ≤ t + x.purchase i (d.price w i) t - d.use w i ∧
      t + x.purchase i (d.price w i) t - d.use w i ≤ d.capacity
    constructor <;> linarith [hb.2,hu.1,hu.2]
theorem toGold (d : GInput p) (hd : (gold p).accepts d) (ha : stable d)
    (x : GPlan p) (hx : (submitted p).feasible d x) :
    (gold p).feasible d (decode d x) := by
  refine ⟨?_,?_,ha _ ?_⟩
  · intro i hi
    refine ⟨hx.1 i.val hi, ?_⟩
    intro q v hv
    rw [decoded d x _ _ _ hi hv]
    exact hx.2 i.val hi _ _ hv
  · intro i q v h
    simp only [decode,submitted]
    split
    · rename_i ok
      obtain ⟨stop,good,lo,up⟩ := ok
      rcases h with a|a|a|a
      · exact (not_le_of_gt stop a).elim
      · exact (a good).elim
      · exact (not_lt_of_ge lo a).elim
      · exact (not_lt_of_ge up a).elim
    · rfl
  · intro w hw i
    exact (inBounds d hd x hx w hw i.val i.isLt).2

/-- Use the original objective directly on the shared conditional path law.
    This statement concerns the public path representation. It does not
    identify arbitrary state kernels with a policy-independent path law. -/
theorem objective (d : GInput p) (x : GPlan p) :
    (gold p).value d (decode d x) = (submitted p).value d x := by rfl

/-- No expectation identity is required. Probability-one events are
    upward closed at the given initial state. -/
def Mono (d : GInput p) := ∀ e f, d.almostSureAt d.firstPrice d.initialFuel e →
    (∀ w, e w → f w) → d.almostSureAt d.firstPrice d.initialFuel f

theorem validSupport (d : GInput p) (hd : (gold p).accepts d) (h : Mono d) :
    stable d := fun F hf => h _ F hd.2.2.2.2 hf
end Refuel

theorem effective (p : GParam) : PlanGraph.Equivalent
    {gold p with accepts := fun d => (gold p).accepts d ∧ Refuel.Mono d} (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d h x hx
    have eq := Refuel.inverse d x hx
    have hv := Refuel.objective d x
    rw [eq] at hv
    exact ⟨x,Refuel.toSubmitted d x hx,eq,hv.symm⟩
  · intro d h x hx
    exact ⟨Refuel.decode d x, Refuel.toGold d h.1 (Refuel.validSupport d h.1 h.2) x hx,
      rfl,Refuel.objective d x⟩
end
#print axioms effective


#check effective

#check effective
