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
open private WholeReference.bit WholeReference.served WholeReference.maxDeadline from WholeReference
open scoped BigOperators
abbrev B := WholeReference.bit
abbrev served {p : GParam} (x : GPlan p) := WholeReference.served x
abbrev maxTime {p : GParam} (d : GInput p) := WholeReference.maxDeadline d
variable {p : GParam}

inductive Reaches (x : GPlan p) (k : K p) : R p → Prop where
  | direct (i : R p) (e : x.last k i = true) : Reaches x k i
  | step (a : Pair p) (e : x.between k a = true) (h : Reaches x k a.val.2) : Reaches x k a.val.1

def sent (x : GPlan p) : Prop := ∀ k i, 0 < served x k i → Reaches x k i
def cuts (x : GPlan p) : Prop :=
  ∀ k (S : R p → Prop) i, S i →
     (∑ j,if S j then B (x.last k j) else 0) +
     (∑ a : Pair p,if S a.val.1 ∧ ¬ S a.val.2 then B (x.between k a) else 0) ≥ served x k i
theorem bn (b : Bool) : 0 ≤ B b := by
  cases b <;> norm_num [B,WholeReference.bit]
theorem sn (x : GPlan p) (k : K p) (i : R p) : 0 ≤ served x k i := by
  refine add_nonneg (bn _) (Finset.sum_nonneg ?_)
  intro a _
  split
  · exact bn _
  · exact le_rfl
theorem cutIff (x : GPlan p) (single : ∀ i, (∑ k, served x k i) = 1) :
    sent x ↔ cuts x := by
  constructor
  · intro h k S i si
    let f (j : R p) := if S j then B (x.last k j) else 0
    let g (a : Pair p) := if S a.val.1 ∧ ¬ S a.val.2 then B (x.between k a) else 0
    have nf (j : R p) (_ : j ∈ Finset.univ) : 0 ≤ f j := by
      dsimp only [f]
      split
      · exact bn _
      · exact le_rfl
    have ng (a : Pair p) (_ : a ∈ Finset.univ) : 0 ≤ g a := by
      dsimp only [g]
      split
      · exact bn _
      · exact le_rfl
    have ff := Finset.sum_nonneg nf
    have gg := Finset.sum_nonneg ng
    rcases le_or_lt (served x k i) 0 with le|gt
    · exact le.trans (add_nonneg ff gg)
    have upper : served x k i ≤ 1 :=
      (Finset.single_le_sum (f := fun l => served x l i) (fun l _ => sn x l i)
        (Finset.mem_univ k)).trans (single i).le
    apply le_trans upper
    change 1 ≤ ∑ j, f j + ∑ a, g a
    have path := h k i gt
    clear gt upper
    induction path with
    | direct j e =>
      have val : f j = 1 := by simp [f,si,e,B,WholeReference.bit]
      exact (val.symm.le.trans (Finset.single_le_sum nf (Finset.mem_univ j))).trans
        (le_add_of_nonneg_right gg)
    | step a e _ ih =>
      by_cases s : S a.val.2
      · exact ih s
      have val : g a = 1 := by simp [g,si,e,s,B,WholeReference.bit]
      exact (val.symm.le.trans (Finset.single_le_sum ng (Finset.mem_univ a))).trans
        (le_add_of_nonneg_left ff)
  · intro h k i pos
    by_contra n
    specialize h k (fun j => ¬Reaches x k j) i n
    apply pos.not_le
    apply le_trans h
    apply add_nonpos <;> apply le_of_eq <;> apply Finset.sum_eq_zero
    · intro j _
      split
      · next q => rw [Bool.eq_false_iff.mpr (fun e => q (.direct j e))]; rfl
      · rfl
    · intro a _
      split
      · next q => rw [Bool.eq_false_iff.mpr (fun e => q.1 (.step a e (not_not.mp q.2)))]; rfl
      · rfl

theorem latest (d : GInput p) (hd : (gold p).accepts d) :
    (∀ i, maxTime d ≥ d.deadline i) ∧ (∃ i, maxTime d = d.deadline i) := by
  have h : (Finset.univ : Finset (R p)).Nonempty := ⟨⟨0,hd.1⟩,Finset.mem_univ _⟩
  obtain ⟨j,_,q⟩ := Finset.exists_max_image Finset.univ d.deadline h
  have ex : ∃ v, (∃ i, v = d.deadline i) ∧ ∀ i, d.deadline i ≤ v :=
     ⟨d.deadline j,⟨j,rfl⟩,fun i => q i (Finset.mem_univ _)⟩
  exact (Classical.epsilon_spec ex).symm

theorem same (d : GInput p) (hd : (gold p).accepts d) (x : GPlan p) (m : ℝ) :
    (submitted p).feasible d (x,m) ↔
    m = maxTime d ∧ (gold p).feasible d x ∧ sent x := by
  dsimp only [submitted,gold,model]
  have lm := latest d hd
  constructor
  · rintro ⟨⟨maxm,⟨j,hj⟩⟩,one,flow,active,cut,seats,cap,exc,start,seq,win,stop,car,rt,ex⟩
    have em : m = maxTime d := by
      obtain ⟨i,e⟩ := lm.2
      exact le_antisymm (hj.trans_le (lm.1 j)) (e.trans_le (maxm i))
    clear hj
    subst m
    refine ⟨rfl,⟨one,flow,fun k => ⟨(active k).2.symm,(active k).1.symm⟩,
        fun k => ⟨seats k,Nat.cast_le.mp (cap k)⟩,exc,?_,?_,?_,?_⟩,(cutIff x one).mpr cut⟩
    · intro k a
      rw [add_right_comm]
      exact (seq k).1 a
    · intro k i
      refine ⟨?_,start k i,(win k i).2.1,(win k i).2.2,stop k i,(rt k i).2,(win k i).1⟩
      rw [add_right_comm]
      exact (seq k).2 i
    · intro k
      exact ⟨(car k).2.2.2,(car k).2.2.1,(car k).1,(car k).2.1⟩
    · intro i
      have existsK : Nonempty (K p) := by
        by_contra no
        haveI : IsEmpty (K p) := not_nonempty_iff.mp no
        have f : (∑ k, served x k i) = 1 := one i
        simp at f
      exact ⟨(ex i).2,(rt (Classical.choice existsK) i).1,(ex i).1⟩
  · rintro ⟨rfl,⟨one,flow,active,seats,exc,seq,win,car,ex⟩,sentAll⟩
    refine ⟨lm,one,flow,fun k => ⟨(active k).2.symm,(active k).1.symm⟩,
        (cutIff x one).mp sentAll,fun k => (seats k).1,fun k => Nat.cast_le.mpr (seats k).2,exc,
        fun k i => (win k i).2.1,?_,
        fun k i => ⟨(win k i).2.2.2.2.2.2,(win k i).2.2.1,(win k i).2.2.2.1⟩,
        fun k i => (win k i).2.2.2.2.1,fun k => ⟨(car k).2.2.1,(car k).2.2.2,(car k).2.1,(car k).1⟩,
        fun k i => ⟨(ex i).2.1,(win k i).2.2.2.2.2.1⟩,fun i => ⟨(ex i).2.2,(ex i).1⟩⟩
    intro k
    constructor
    · intro a
      rw [add_right_comm]
      exact seq k a
    · intro i
      rw [add_right_comm]
      exact (win k i).1

theorem cost (d : GInput p) (x : GPlan p) (m : ℝ) :
    (gold p).value d x = (submitted p).value d (x,m) := by
  dsimp only [gold,model,submitted]
  simp only [WholeReference.bit,Finset.sum_add_distrib,Finset.mul_sum,mul_add,add_comm,add_assoc,add_left_comm]

def delivered (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  {gold p with feasible := fun d x => (gold p).feasible d x ∧ sent x}

theorem byTime (d : GInput p) (inc : ∀ a : Pair p,0 < d.interDistance a/d.speed+d.service a.val.1)
    (x : GPlan p) (h : (gold p).feasible d x) : sent x := by
  intro k i pos
  by_contra n
  let L := Finset.univ.filter (fun j : R p => ¬Reaches x k j ∧ 0 < served x k j)
  obtain ⟨j,hj,q⟩ := Finset.exists_max_image L (x.pickup k)
    (show L.Nonempty from ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,n,pos⟩⟩)
  obtain ⟨nj,pj⟩ := (Finset.mem_filter.mp hj).2
  have last : x.last k j = false := Bool.eq_false_iff.mpr (fun e => nj (.direct j e))
  have stop (a : Pair p) (ja : a.val.1 = j) : x.between k a = false := by
    apply Bool.eq_false_iff.mpr
    intro e
    subst j
    have inc' := h.2.2.2.2.2.1 k a
    simp only [e,WholeReference.bit,if_true,sub_self,mul_zero,sub_zero] at inc'
    have sj : 0 < served x k a.val.2 := by
      apply lt_of_lt_of_eq _ (h.2.1 k a.val.2)
      apply add_pos_of_nonneg_of_pos (bn _)
      apply lt_of_lt_of_le _ (Finset.single_le_sum
        (f := fun b : Pair p => if b.val.2 = a.val.2 then WholeReference.bit (x.between k b) else 0)
        _ (Finset.mem_univ a))
      · simp [WholeReference.bit,e]
      · intro b _
        dsimp only
        split
        · exact bn _
        · exact le_rfl
    have mem : a.val.2 ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
       fun r => nj (.step a e r),sj⟩
    have le := q _ mem
    linarith only [inc a,inc',le]
  have zero : served x k j = 0 := by
    unfold served WholeReference.served
    rw [last,show WholeReference.bit false = 0 from rfl,zero_add]
    apply Finset.sum_eq_zero
    intro a _
    split
    · next eq => rw [stop a eq]; rfl
    · rfl
  exact pj.ne zero.symm

theorem rawTime (d : GInput p) (hd : (gold p).accepts d)
    (inc : ∀ a : Pair p,0 < d.interDistance a/d.speed+d.service a.val.1)
    (x : GPlan p) :
    (gold p).feasible d x ↔ (submitted p).feasible d (x,maxTime d) := by
  rw [same d hd]
  exact ⟨fun h => ⟨rfl,h,byTime d inc x h⟩,fun h => h.2.1⟩

theorem fullClaim (p : GParam) : PlanGraph.Equivalent (delivered p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x h
    exact ⟨(x,maxTime d),(same d hd x _).mpr ⟨rfl,h⟩,rfl,(cost d x _).symm⟩
  · intro d hd x h
    exact ⟨x.1,((same d hd x.1 x.2).mp h).2,rfl,cost d x.1 x.2⟩
end
#print axioms cutIff
#print axioms same
#print axioms cost
#print axioms rawTime
#print axioms fullClaim





#check fullClaim

#check cutIff
#check same
#check cost
#check rawTime
#check fullClaim
