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
set_option maxRecDepth 6400
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
open WholeReference
private theorem revbit {a b : Bool} (h : a = false → b = false) (k : b = true) : a = true := by
  cases a <;> simp_all
private theorem invbit {a b : Bool} (h : b = true → a = true) (k : a = false) : b = false := by
  cases b <;> simp_all
theorem effective (p : GParam) (d : GInput p) (dense : ∀ g t, d.limited g t = true) :
    ∀ x : GPlan p, ((gold p).feasible d x ↔ (submitted p).feasible d x) ∧
      (gold p).observe d x = (submitted p).observe d x ∧ (gold p).value d x = (submitted p).value d x := by
  intro x
  refine ⟨?_,rfl,rfl⟩
  constructor
  · intro h
    obtain ⟨a,b,c,e,f,g⟩ := h
    refine ⟨?_,?_,fun l => (b l).1, ?_,fun l => ⟨(b l).2.2.2,(b l).2.1⟩,
      fun s => ⟨(c s).2,(c s).1⟩,?_,fun w => (f w).2.2.2.1,fun w => (f w).2.2.2.2.1,
      fun w i t => (f w).2.2.1 i t (dense i t),fun w => ⟨(f w).2.2.2.2.2.1,(f w).2.2.2.2.2.2.1⟩,
      fun w => ⟨(f w).2.2.2.2.2.2.2.2,(f w).2.2.2.2.2.2.2.1⟩,g⟩
    · intro i
      exact ⟨fun l t ht => ⟨revbit ((a i).2.2.1 l t) ht,trivial⟩,
        fun s => revbit ((a i).2.2.2 s),(a i).2.1.symm,(a i).1⟩
    · intro w i
      have h := (f w).1 i
      exact ⟨fun l t ht => ⟨revbit (h.2.2.1 l t) ht,lt_of_not_ge (fun le => Bool.false_ne_true (((f w).2.1 i l t le).symm.trans ht))⟩,
        fun s => revbit (h.2.2.2 s),h.2.1.symm,h.1⟩
    · intro l
      exact_mod_cast (b l).2.2.1
    · intro i t
      have he := (e i t).2
      split
      · next ht =>
        simp only [dense, Bool.true_and, decide_eq_true_eq, if_pos (show p.firstEnd < t.val from ht)] at he
        exact ⟨he.2,he.1⟩
      · next ht =>
        have hle := le_of_not_gt ht
        simp only [dense, Bool.true_and, decide_eq_true_eq, if_neg (not_lt_of_ge hle)] at he
        exact ⟨(e i t).1 (dense i t) hle,he⟩
  · rintro ⟨a,b,c,e,f,g,l,m,n,o,u,v,w⟩
    refine ⟨?_,?_,fun i => ⟨(g i).2,(g i).1⟩,?_,?_,w⟩
    · intro i
      exact ⟨(a i).2.2.2,(a i).2.2.1.symm,fun l t => invbit (fun h => ((a i).1 l t h).1),
        fun s => invbit ((a i).2.1 s)⟩
    · intro i
      refine ⟨c i,(f i).2,?_,(f i).1⟩
      exact_mod_cast e i
    · intro i t
      have hl := l i t
      constructor
      · intro _ le
        rw [if_neg (not_lt_of_ge le)] at hl
        exact hl.1
      · simp only [dense, Bool.true_and, decide_eq_true_eq]
        split
        · next ht =>
          rw [if_pos ht] at hl
          exact ⟨hl.2, hl.1⟩
        · next ht =>
          rw [if_neg ht] at hl
          exact hl.2
    · intro z
      refine ⟨?_,?_,fun i t _ => o z i t,m z,n z,(u z).1,(u z).2,(v z).2,(v z).1⟩
      · intro i
        exact ⟨(b z i).2.2.2,(b z i).2.2.1.symm,fun l t => invbit (fun h => ((b z i).1 l t h).1),
          fun s => invbit ((b z i).2.1 s)⟩
      · intro i j t le
        exact Bool.eq_false_iff.mpr (fun h => (not_lt_of_ge le) (((b z i).1 j t h).2))
end
#print axioms effective


#check effective

#check effective
