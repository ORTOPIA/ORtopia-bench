import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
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
open private WholeReference.bit WholeReference.sequenceRow WholeReference.loss from WholeReference
open scoped BigOperators
variable {p : GParam}
abbrev B : Bool → ℝ := WholeReference.bit
theorem bitImp {b c : Bool} : B b ≤ B c ↔ (b = true → c = true) := by
  cases b <;> cases c <;> norm_num [B,WholeReference.bit]
theorem nonnegBit (b : Bool) : 0 ≤ B b := by
  cases b <;> norm_num [B,WholeReference.bit]
theorem liftBit {b c : Bool} {z : ℝ} (h : b = true → c = true)
    (hz : 0 ≤ z) (e : c = true → B b ≤ z) : B b ≤ z := by
  cases b with
  | false => exact hz
  | true => exact e (h rfl)
theorem follows {a b c d u : Bool} {P : Prop} (h : WholeReference.sequenceRow a b c d u ∨
    (P ∧ a = false)) (e : a = true) :
    c = true ∧ d = true ∧ u = true := by
  rcases h with h|h
  · have k := le_add_of_nonneg_right (a := B a) (nonnegBit b)
    exact ⟨bitImp.mp (k.trans h.2.1) e,bitImp.mp (k.trans h.2.2.1) e, bitImp.mp h.1 e⟩
  · simp [e] at h
theorem combine {a b c d u : Bool} {P Q R : Prop}
    (hc : c = true → Q) (hd : d = true → R)
    (ha : a = true → ¬P ∧ Q ∧ R) (hb : b = true → ¬P ∧ R ∧ Q)
    (h : ¬P ∧ Q ∧ R → WholeReference.sequenceRow a b c d u) :
    WholeReference.sequenceRow a b c d u ∨ (P ∧ a = false) := by
  by_cases z : P
  · right
    exact ⟨z,Bool.eq_false_iff.mpr (fun e => (ha e).1 z)⟩
  left
  by_cases ok : ¬P ∧ Q ∧ R
  · exact h ok
  have af := Bool.eq_false_iff.mpr (fun e => ok (ha e))
  have bf := Bool.eq_false_iff.mpr (fun e => ok ⟨(hb e).1,(hb e).2.2,(hb e).2.1⟩)
  have cd : ¬ (c = true ∧ d = true) := fun e => ok ⟨z,hc e.1,hd e.2⟩
  rw [af,bf]
  refine ⟨nonnegBit _,?_,?_,?_⟩
  · simpa only [B,WholeReference.bit,Bool.false_eq_true,if_false,zero_add] using nonnegBit c
  · simpa only [B,WholeReference.bit,Bool.false_eq_true,if_false,zero_add] using nonnegBit d
  · cases c <;> cases d <;> norm_num [WholeReference.bit] at cd ⊢

theorem same (d : GInput p) (x : GPlan p) :
    (gold p).feasible d x ↔ (submitted p).feasible d x := by
  dsimp only [gold,model,submitted]
  constructor
  · rintro ⟨ass,room,doc,call,anti,trans,od,orr,cross,loss,seq,act,overD,overR,idleD,idleR⟩
    have de i a := bitImp.mp (doc i a).1
    have re i r := bitImp.mp (room i r).1
    have dr i j a (e : i ≠ j) := (od i j a).resolve_right (fun q => e q.1)
    have rr i j r (e : i ≠ j) := (orr i j r).resolve_right (fun q => e q.1)
    refine ⟨de,re,?_,?_,?_,fun i => ⟨(ass i).1,(ass i).2.1⟩,call,fun i a _ => (doc i a).2.1,
       fun i r _ => (room i r).2,fun i a => (doc i a).2.2,
       fun i => ⟨(ass i).2.2.1,(ass i).2.2.2.1⟩,anti,
       fun i j k q => trans i j k q.1 q.2.2 q.2.1,fun i j a q => (dr i j a q.1).1,
       fun i j a q => (dr i j a q.1).2,fun i j r q => (rr i j r q.1).1,fun i j r q => (rr i j r q.1).2,
       ?_,fun s i => ⟨(act s i).1,(act s i).2.1⟩,fun s i => (act s i).2.2,
       fun i j s => seq s i j, fun s a => ⟨(idleD s a).1,(idleD s a).2.1⟩,
       fun s r => ⟨(idleR s r).1,(idleR s r).2.1⟩,overD,overR,?_,fun s r => (idleR s r).2.2,
       fun s => (loss s).symm⟩
    · intro i j e z
      subst j
      exact Bool.noConfusion ((ass i).2.2.2.2.symm.trans e)
    · intro i j a e
      obtain ⟨u,v,w⟩ := follows (od i j a) e
      exact ⟨fun z => by subst j; exact Bool.noConfusion ((ass i).2.2.2.2.symm.trans w),de i a u,de j a v⟩
    · intro i j r e
      obtain ⟨u,v,w⟩ := follows (orr i j r) e
      exact ⟨fun z => by subst j; exact Bool.noConfusion ((ass i).2.2.2.2.symm.trans w),re i r u,re j r v⟩
    · intro i j a r h
      have z := cross i j a r h.1.1 h.1.2.1 h.1.2.2 h.2.2.1 h.2.2.2
      simpa only [WholeReference.bit,ge_iff_le,add_comm,add_left_comm,add_assoc] using z
    · intro s a
      simpa only [WholeReference.bit,ge_iff_le,mul_comm] using (idleD s a).2.2
  · rintro ⟨de,re,diag,ds,rs,ass,call,doc,room,start,plan,anti,trans,do1,do2,ro1,ro2,cross,
      act,wait,seq,noD,noR,overD,overR,idleD,idleR,loss⟩
    refine ⟨fun i => ⟨(ass i).1,(ass i).2,(plan i).1,(plan i).2,
       Bool.eq_false_iff.mpr (fun h => diag i i h rfl)⟩,
       fun i r => ⟨bitImp.mpr (re i r),liftBit (re i r) (nonnegBit _) (room i r)⟩,
       fun i a => ⟨bitImp.mpr (de i a),liftBit (de i a) (add_nonneg (nonnegBit _) (nonnegBit _)) (doc i a),
         start i a⟩,call,anti,fun i j k h l m => trans i j k ⟨h,m,l⟩,?_,?_,?_,
       fun s => (loss s).symm,fun s i j => seq i j s,fun s i => ⟨(act s i).1,(act s i).2,wait s i⟩,
       overD,overR,?_,fun s r => ⟨(noR s r).1,(noR s r).2,idleR s r⟩⟩
    · intro i j a
      exact combine (de i a) (de j a) (ds i j a)
        (fun e => ⟨Ne.symm (ds j i a e).1,(ds j i a e).2⟩)
        (fun h => ⟨do1 i j a h,do2 i j a h⟩)
    · intro i j r
      exact combine (re i r) (re j r) (rs i j r)
        (fun e => ⟨Ne.symm (rs j i r e).1,(rs j i r e).2⟩)
        (fun h => ⟨ro1 i j r h,ro2 i j r h⟩)
    · intro i j a r h u v w z
      simpa only [WholeReference.bit,ge_iff_le,add_comm,add_left_comm,add_assoc] using
        cross i j a r ⟨⟨h,u,v⟩,h,w,z⟩
    · intro s a
      refine ⟨(noD s a).1,(noD s a).2,?_⟩
      simpa only [WholeReference.bit,ge_iff_le,mul_comm] using idleD s a
theorem fullClaim (p : GParam) : PlanGraph.Equivalent (gold p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d _ x h
    exact ⟨x,(same d x).mp h,rfl,rfl⟩
  · intro d _ x h
    exact ⟨x,(same d x).mpr h,rfl,rfl⟩
end
#print axioms combine
#print axioms same
#print axioms fullClaim

#check fullClaim

theorem R13exact : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := fullClaim
#print axioms R13exact
#check R13exact
#check combine
#check same
#check fullClaim
