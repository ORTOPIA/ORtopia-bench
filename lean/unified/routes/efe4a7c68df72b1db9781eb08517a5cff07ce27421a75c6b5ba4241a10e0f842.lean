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
open scoped BigOperators
set_option maxHeartbeats 3900000
namespace Theatre
variable {α : Type} [DecidableEq α]
def ticket (a b : α) : ℝ := if a=b then 1 else 0
def flag (a b c : α) (h : Bool) : Bool := if a=c ∧ b=c then h else false
def links (a b c : α) (f g h : Bool) : Prop :=
  (ticket a c + ticket b c - 1 ≤ bit f + bit g ∧ bit f + bit g ≤ min (ticket a c) (ticket b c)) ∧ bit f ≤ bit h
theorem pack (a b c : α) (h k : Bool) (dis : h=true → k=false)
    (need : a=b → h=true ∨ k=true) : links a b c (flag a b c h) (flag b a c k) h := by
  by_cases x : a=c <;> by_cases y : b=c
  · subst b
    subst a
    have n := need rfl
    cases h <;> cases k <;> norm_num [links,flag,ticket,bit] at n dis ⊢
  all_goals cases h <;> norm_num [links,ticket,flag,bit,x,y]
theorem coordinate (a b c : α) (h j : Bool) (z : bit j ≤ bit h) :
    ticket a c+ticket b c+bit j-2 ≤ bit (flag a b c h) := by
  by_cases x : a=c <;> by_cases y : b=c <;> cases j <;> cases h <;>
    norm_num [flag,ticket,bit,x,y] at z ⊢
theorem unpack (a b : α) (f g : α → Bool) (h k : Bool)
    (l : ∀ c, links a b c (f c) (g c) h) (m : ∀ c, links b a c (g c) (f c) k)
    (e : a=b) : h=true ∨ k=true := by
  subst b
  have low := (l a).1.1
  have x := (l a).2
  have y := (m a).2
  by_contra n
  have nh : h ≠ true := fun e => n (.inl e)
  have nk : k ≠ true := fun e => n (.inr e)
  simp only [ticket,ite_true,bit,nh,nk,ite_false] at low x y
  linarith
theorem bt (h k : Bool) : bit h ≤ bit k ↔ (h=true → k=true) := by
  cases h <;> cases k <;> norm_num [bit]
theorem asymm (h k : Bool) : bit h + bit k ≤ 1 ↔ (h=true → k=false) := by
  cases h <;> cases k <;> norm_num [bit]
theorem move (h j k : Bool) : bit h + bit j - 1 ≤ bit k ↔ (h=true → j=true → k=true) := by
  cases h <;> cases j <;> cases k <;> norm_num [bit]
theorem assign (a b : α) (h : Bool) : ticket a b ≤ bit h ↔ (a=b → h=true) := by
  by_cases u : a=b <;> cases h <;> norm_num [bit,ticket,u]
theorem available (a b : α) (h k : Bool) : ticket a b ≤ bit h+bit k ↔ (a=b → h=true ∨ k=true) := by
  by_cases u : a=b <;> cases h <;> cases k <;> norm_num [bit,ticket,u]
theorem comp (a b : α) : 1-(if a=b then (1:ℝ) else 0) = if a=b then 0 else (1:ℝ) := by
  split <;> norm_num
theorem zero (b : Bool) : bit b = 0 ↔ b=false := by cases b <;> norm_num [bit]
theorem both {p : GParam} (d : GInput p) (x : GPlan p) :
    (gold p).feasible d x ↔ (submitted p).feasible d x := by
  simp only [gold,WholeReference.model,feasible,submitted,bit,comp]
  constructor
  · rintro ⟨iok,cal,shift,self,dis,trans,need,seq,plan,st,rm,ot,rt⟩
    let f := fun i j a => flag (x.assignedStaff i) (x.assignedStaff j) a (x.precedes i j)
    let g := fun i j a => flag (x.assignedRoom i) (x.assignedRoom j) a (x.precedes i j)
    refine ⟨⟨fun i => (iok i).1,fun n => ⟨fun i => le_trans (iok i).1 (plan n i),st n,rm n⟩⟩,
      ?_,fun a => (bt _ _).mpr (cal a),?_,?_,shift,fun i => (zero _).mpr (self i),
      fun i j _ => (asymm _ _).mpr (dis i j),
      fun i j ij k hh => (move _ _ _).mpr (trans i j k ij hh.1 hh.2),⟨f,g,?_,?_⟩,
      fun i n => plan n i,fun i j ne n => seq n i j ne,fun i a n => ot n i a,fun i r n => rt n i r⟩
    · intro i
      simp
    · intro i a
      exact ⟨(available _ _ _ _).mpr (by rintro rfl;exact (iok i).2.2.2.2),
        (assign _ _ _).mpr (by rintro rfl;exact (iok i).2.1)⟩
    · intro i r
      exact ⟨(assign _ _ _).mpr (by rintro rfl;exact (iok i).2.2.2.1),
        (assign _ _ _).mpr (by rintro rfl;exact (iok i).2.2.1)⟩
    · intro i
      simp [f,g,flag,self]
    · intro i j ne
      have sf := fun a => pack (x.assignedStaff i) (x.assignedStaff j) a _ _ (dis i j) (fun e => need i j ne (.inl e))
      have rf := fun r => pack (x.assignedRoom i) (x.assignedRoom j) r _ _ (dis i j) (fun e => need i j ne (.inr e))
      exact ⟨sf,rf,fun a r => ⟨coordinate _ _ _ _ _ (rf r).2,coordinate _ _ _ _ _ (sf a).2⟩⟩
  · rintro ⟨⟨sched,dom⟩,_,call,sa,ra,shift,self,dis,trans,⟨f,g,_,sync⟩,plan,seq,st,rm⟩
    refine ⟨?_,fun a => (bt _ _).mp (call a),shift,fun i => (zero _).mp (self i),?_,
      fun i j k ij ik jk => (move _ _ _).mp (trans i j ij k ⟨ik,jk⟩),?_,
      fun n i j h => seq i j h n,fun n i => plan i n,fun n => (dom n).2.1,fun n => (dom n).2.2,
      fun n i a => st i a n,fun n i r => rm i r n⟩
    · intro i
      specialize sa i (x.assignedStaff i)
      specialize ra i (x.assignedRoom i)
      exact ⟨sched i,(assign _ _ _).mp sa.2 rfl,(assign _ _ _).mp ra.2 rfl,
        (assign _ _ _).mp ra.1 rfl,(available _ _ _ _).mp sa.1 rfl⟩
    · intro i j
      by_cases h : i=j
      · subst j; exact fun _ => (zero _).mp (self i)
      · exact (asymm _ _).mp (dis i j h)
    · intro i j ne h
      obtain eq|eq := h
      · exact unpack _ _ (f i j) (f j i) _ _ (sync i j ne).1 (sync j i (Ne.symm ne)).1 eq
      · exact unpack _ _ (g i j) (g j i) _ _ (sync i j ne).2.1 (sync j i (Ne.symm ne)).2.1 eq
end Theatre
theorem fullClaim : ∀ p, PlanGraph.Equivalent (gold p) (submitted p) := by
  intro p
  have val (d : GInput p) (x : GPlan p) : (gold p).value d x = (submitted p).value d x := by
    simp only [gold,WholeReference.model,submitted,bit,Nat.cast_succ]
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d _ x h => ⟨x,(Theatre.both d x).mp h,rfl,(val d x).symm⟩
  · exact fun d _ x h => ⟨x,(Theatre.both d x).mpr h,rfl,val d x⟩
end
#print axioms Theatre.both
#print axioms fullClaim

theorem R13exact : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := fullClaim
#print axioms R13exact
#check R13exact
#check Theatre.both
#check fullClaim
