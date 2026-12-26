import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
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
open WholeReference
open scoped BigOperators
namespace Machine
open private WholeReference.nbit WholeReference.bit from WholeReference
variable {p : GParam} {d : GInput p}
def token (b : Bool) : ℝ := if b then 1 else 0
theorem asReal (b : Bool) : (WholeReference.nbit b:ℝ) = token b := by
  cases b <;> norm_num [token,WholeReference.nbit]
theorem same (b : Bool) : WholeReference.bit b = token b := asReal b
theorem mask (a b : Bool) : token (a && b) = if a then token b else 0 := by
  cases a <;> simp [token]

def encode (d : GInput p) (x : Raw p) : (submitted p).Raw d :=
  (x.toPlan,x.used,x.order,(fun i => x.start i + x.length i),x.makespan)

theorem original (x : Raw p) (h : (gold p).feasible d x) :
    (submitted p).observe d (encode d x) = (gold p).observe d x := by
  have e : (fun i g r => d.allows i g r && x.choice i g r) = x.choice := by
    funext i g r
    cases a : x.choice i g r with
    | true => simp [h.1.1 i g r a]
    | false => simp
  exact congrArg (fun u => Plan.mk u x.start x.length) e

theorem forward (x : Raw p) (h : (gold p).feasible d x) :
    (submitted p).feasible d (encode d x) := by
  obtain ⟨⟨pad,pick,used,duration,nn,m,pr⟩,rel⟩ := h
  have omit (i : O p) (g : G p i) (r : R p) :
      (if d.allows i g r then (if x.choice i g r then (1:ℝ) else 0) else 0) = token (x.choice i g r) := by
    cases a : x.choice i g r with
    | true => simp [token,pad i g r a]
    | false => simp [token]
  dsimp only [submitted,encode]
  refine ⟨⟨m,fun i => ⟨(nn i).2.1,(nn i).1,add_nonneg (nn i).1 (nn i).2.1⟩⟩,
    ?_,?_,?_,fun _ => rfl,fun i j e => pr j i e,?_,?_,fun i => (nn i).2.2⟩
  · intro i g
    have a := congrArg (Nat.cast (R := ℝ)) (pick i g)
    simpa only [omit,Nat.cast_sum,asReal,Nat.cast_one] using a
  · intro i r
    constructor
    · have a := congrArg (Nat.cast (R := ℝ)) (used i r).symm
      simp only [omit]
      simp only [Nat.cast_sum,asReal] at a
      exact a
    · split <;> norm_num
  · intro i g
    simpa only [omit,same] using duration i g
  · intro i j r a
    have k := (rel i j r a).1
    simp only [same] at k
    exact k
  · intro i j r a
    have k := (rel i j r a).2
    simp only [same] at k
    exact k

def decode (d : GInput p) (y : (submitted p).Raw d) : Raw p :=
  ⟨(submitted p).observe d y,y.2.1,y.2.2.1,y.2.2.2.2⟩

theorem reverse (y : (submitted p).Raw d) (h : (submitted p).feasible d y) :
    (gold p).feasible d (decode d y) := by
  obtain ⟨⟨m,nn⟩,pick,used,duration,eq,pr,lo,hi,cap⟩ := h
  refine ⟨⟨?_,?_,?_,?_,?_,m,?_⟩,?_⟩
  · intro i g r a
    exact (Bool.and_eq_true _ _ |>.mp a).1
  · intro i g
    apply (Nat.cast_injective (R := ℝ))
    simp only [Nat.cast_sum,asReal,Nat.cast_one]
    dsimp only [decode,submitted]
    simp only [mask]
    exact pick i g
  · intro i r
    apply (Nat.cast_injective (R := ℝ))
    simp only [Nat.cast_sum,asReal]
    dsimp only [decode,submitted]
    simp only [mask]
    exact (used i r).1.symm
  · intro i g
    simp only [same]
    dsimp only [decode,submitted]
    simp only [mask]
    exact duration i g
  · intro i
    exact ⟨(nn i).2.1,(nn i).1,(eq i).symm.trans_le (cap i)⟩
  · intro i j a
    exact (eq i).symm.trans_le (pr j i a)
  · intro i j r a
    simp only [same]
    exact ⟨lo i j r a,hi i j r a⟩
end Machine

theorem effective (p : GParam) : PlanGraph.Equivalent (gold p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d _ x h
    exact ⟨_,Machine.forward x h,Machine.original x h,rfl⟩
  · intro d _ y h
    exact ⟨_,Machine.reverse y h,rfl,rfl⟩
end
#print axioms Machine.forward
#print axioms Machine.reverse
#print axioms effective


#check effective

theorem R13exact : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := effective
#print axioms R13exact
#check R13exact
#check Machine.forward
#check Machine.reverse
#check effective
