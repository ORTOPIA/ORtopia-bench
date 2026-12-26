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
open WaitAndRouting
open scoped BigOperators
namespace Journey
variable {p : GParam} (d : Input p)
abbrev Walk (u : L p) (w : Finset (L p)) (T : ℝ) :=
  ∃ (m : ℕ) (r : ℕ → L p), r 0 = u ∧ r m = d.depot ∧
    (∀ j ∈ w,∃ i, i ≤ m ∧ r i=j) ∧ ∑ i : Fin m, d.drive (r i.val) (r (i.val+1)) ≤ T
theorem path (u : L p) (xs : List (L p)) : ∃ (m : ℕ) (r : ℕ → L p),
    r 0=u ∧ r m=d.depot ∧ (∀ j ∈ xs,∃ i, i≤m ∧ r i=j) ∧
    (∑ i : Fin m, d.drive (r i.val) (r (i.val+1))) = travel d u xs := by
  induction xs generalizing u with
  | nil =>
    refine ⟨1,fun i => if i=0 then u else d.depot,?_⟩
    simp [travel]
  | cons v xs ih =>
    obtain ⟨m,r,h,g,t,e⟩ := ih v
    let f : ℕ → L p := fun i => Nat.casesOn i u r
    refine ⟨m+1,f,rfl,g,?_,?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|w
      · exact ⟨1,by omega,h⟩
      · obtain ⟨i,a,b⟩ := t j w
        exact ⟨i+1,by omega,b⟩
    · rw [Fin.sum_univ_succ,travel]
      change d.drive u (r 0) + (∑ i : Fin m, d.drive (r i.val) (r (i.val+1))) = _
      rw [h,e]
abbrev Admissible := Walk d d.depot d.early d.duration ∧
  ∀ o, ((d.calls o).map Prod.snd).Nodup
theorem public (hd : (gold p).accepts d) : Admissible d := by
  obtain ⟨xs,_,e,h⟩ := hd.2.2.2.2.2.2.1
  obtain ⟨m,r,a,b,t,c⟩ := path d d.depot xs
  refine ⟨⟨m,r,a,b,?_,c.trans_le h⟩,fun o => (hd.2.2.2.2.2.2.2.2 o).2.1⟩
  intro j hj
  by_cases u : j=d.depot
  · exact ⟨0,Nat.zero_le _,a.trans u.symm⟩
  · exact t j (List.mem_toFinset.mp (by rw [e]; exact Finset.mem_erase.mpr ⟨u,hj⟩))
abbrev Ready (s : State p) (a : Action p) :=
  a.accept ⊆ s.newCalls ∧ (a.dest ∈ s.pending ∪ a.accept ∨ a.dest=s.pos ∨ a.dest=d.depot) ∧
  (a.dest=d.depot → ∀ j ∈ s.pending ∪ a.accept, j=s.pos) ∧
  Walk d s.pos (s.pending ∪ a.accept) (d.duration-s.time-(if s.pos=a.dest then d.waitTime else 0))
def Advance (o : O p) (s : State p) (a : Action p) : State p :=
  let f := after d o s a
  { f with newCalls := if stopped d s a then ∅ else f.newCalls }
def Run (o : O p) (a : Plan p) : ℕ → State p
  | 0 => initial d
  | k+1 => Advance d o (Run o a k) (a k (Run o a k))
abbrev Trace (p : GParam) := O p → ℕ → State p
abbrev Ends (a : Plan p) (o : O p) (k : ℕ) :=
  0 < k ∧ k ≤ p.epochBound ∧
  (∀ i, i ≤ k → (0 ≤ (Run d o a i).time ∧ (Run d o a i).time ≤ d.duration) ∧
    Ready d (Run d o a i) (a i (Run d o a i))) ∧
  ∀ i, i < k → (i+1=k ↔ stopped d (Run d o a i) (a i (Run d o a i)))
abbrev Valid (a : Plan p) (m : O p → ℕ) := ∀ o, Ends d a o (m o)
-- Depot with no pending calls is terminal after a return, or at the end of the last wait.
theorem stop (o : O p) (s : State p) (a : Action p) :
    stopped d s a ↔ (after d o s a).pos=d.depot ∧ (after d o s a).pending=∅ ∧
      (s.pos ≠ d.depot ∨ (after d o s a).time=d.duration) := by
  by_cases h : a.dest = s.pos
  · subst_vars
    simp only [stopped,after,h,if_true,ne_eq,not_true_eq_false,false_or]
    tauto
  · by_cases e : a.dest=d.depot
    · have ne : s.pos ≠ d.depot := fun hy => h (e.trans hy.symm)
      simp only [stopped,after,if_neg h,e,ne,ne_eq]
      simp [Ne.symm ne,ne]
    · simp [stopped,after,e]
theorem requests (o : O p) (s : State p) (a : Action p) (j : L p) :
    j ∈ (after d o s a).newCalls ↔
    ∃ i : Fin (d.calls o).length,
       (s.time < ((d.calls o).get i).1 ∧ ((d.calls o).get i).1 ≤ (after d o s a).time) ∧
       ((d.calls o).get i).2 = j := by
  simp only [after,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨u,⟨h,g⟩,e⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h
    exact ⟨i,g,e⟩
  · rintro ⟨i,h,g⟩
    exact ⟨_,⟨List.get_mem _ i.val i.isLt,h⟩,g⟩
abbrev Init (s : State p) := s.pos = d.depot ∧ s.time=0 ∧ s.pending=d.early ∧ s.newCalls=∅
abbrev Moves (s : State p) (a : Action p) (v : State p) :=
  v.pos=a.dest ∧ v.time=s.time+d.drive s.pos a.dest ∧
    ∀ j, j ∈ v.pending ↔ j ∈ s.pending ∪ a.accept ∧ j≠s.pos
abbrev Waits (s : State p) (a : Action p) (v : State p) :=
  v.pos=s.pos ∧ v.time=s.time+d.waitTime ∧ v.pending=s.pending ∪ a.accept
abbrev Physical (o : O p) (s : State p) (a : Action p) (v : State p) :=
  v.pos=(after d o s a).pos ∧ v.time=(after d o s a).time ∧ v.pending=(after d o s a).pending
theorem motion (o : O p) (s : State p) (a : Action p) (v : State p) :
    Physical d o s a v ↔ (s.pos≠a.dest → Moves d s a v) ∧ (s.pos=a.dest → Waits d s a v) := by
  by_cases e : s.pos=a.dest
  · simp [Physical,after,e,Waits]
  · simp only [Physical,after,if_neg (Ne.symm e),Moves,e,ne_eq,not_false_eq_true,true_implies,
      false_implies,and_true]
    rw [Finset.ext_iff]
    simp only [Finset.mem_erase,and_comm]
abbrev Mark (s v : State p) :=
  v.pos=d.depot ∧ v.pending=∅ ∧ (s.pos≠d.depot ∨ v.time=d.duration)
abbrev See (o : O p) (s v : State p) (i k : ℕ) :=
  ∀ j, j ∈ v.newCalls ↔ i+1 < k ∧
    ∃ b : Fin (d.calls o).length,
      (s.time < ((d.calls o).get b).1 ∧ ((d.calls o).get b).1 ≤ v.time) ∧
      ((d.calls o).get b).2=j
theorem transition (o : O p) (s : State p) (a : Action p) (v : State p)
    (i k : ℕ) (hi : i < k) (h : Physical d o s a v) :
    ((i+1=k ↔ Mark d s v) ∧ See d o s v i k) ↔
    (i+1=k ↔ stopped d s a) ∧ v.newCalls=(Advance d o s a).newCalls := by
  unfold Mark See
  rw [h.1,h.2.2,h.2.1,← stop d o]
  simp only [← requests d o s a]
  apply and_congr_right
  intro e
  rw [Finset.ext_iff]
  by_cases h' : i+1=k
  · simp [Advance,e.mp h',h']
  · simp [Advance,mt e.mpr h',show i+1<k by omega]
theorem stateEq (s t : State p) (a : s.pos=t.pos) (b : s.time=t.time)
    (c : s.pending=t.pending) (e : s.newCalls=t.newCalls) : s=t := by
  cases s;cases t;simp_all

theorem back (a : Plan p) (t : Trace p) (m : O p → ℕ)
    (h : (submitted p).feasible d (a,t,m)) :
    Valid d a m ∧ ∀ o i, i ≤ m o → t o i=Run d o a i := by
  obtain ⟨_,u,v,w,g,f,_,z,b,k⟩ := h
  have next (o : O p) (i : ℕ) (e : i < m o) :
      t o (i+1) = Advance d o (t o i) (a i (t o i)) ∧
      (i+1=m o ↔ stopped d (t o i) (a i (t o i))) := by
    have h' := (motion d o (t o i) (a i (t o i)) (t o (i+1))).mpr
      ⟨fun he => g o i ⟨e,he⟩,fun he => f o i ⟨e,he⟩⟩
    obtain ⟨he,hb⟩ := (transition d o _ _ _ _ _ e h').mp
      ⟨z o i e,fun j => b o i j e⟩
    exact ⟨stateEq _ _ h'.1 h'.2.1 h'.2.2 hb,he⟩
  have eq (o : O p) (i : ℕ) (e : i ≤ m o) : t o i=Run d o a i := by
    induction i with
    | zero =>
      obtain ⟨h1,h2,h3,h4⟩ := u o
      exact stateEq _ _ h1 h2 h3 h4
    | succ i ih =>
      rw [Run,(next o i e).1,ih (by omega)]
  refine ⟨fun o => ⟨(k o).1,(k o).2.1,?_,?_⟩,eq⟩
  · intro i e
    rw [←eq o i e]
    exact ⟨v o i e,w o i e⟩
  · intro i e
    rw [←eq o i e.le]
    exact (next o i e).2
theorem advance (o : O p) (a : Plan p) (i : ℕ) :
    Physical d o (Run d o a i) (a i (Run d o a i)) (Run d o a (i+1)) := by
  rw [Run];exact ⟨rfl,rfl,rfl⟩
theorem arrival (o : O p) (a : Plan p) (k : ℕ) (h : Ends d a o k)
    (i : ℕ) (e : i < k) :
    (i+1=k ↔ Mark d (Run d o a i) (Run d o a (i+1))) ∧
    See d o (Run d o a i) (Run d o a (i+1)) i k :=
  (transition d o _ _ _ _ _ e (advance d o a i)).mpr ⟨h.2.2.2 i e,by rw [Run]⟩
theorem fwd (hd : Admissible d) (a : Plan p) (m : O p → ℕ) (h : Valid d a m) :
    (submitted p).feasible d (a,fun o => Run d o a,m) := by
  refine ⟨hd.1,fun _ => ⟨rfl,rfl,rfl,rfl⟩,
    fun o i e => ((h o).2.2.1 i e).1,fun o i e => ((h o).2.2.1 i e).2,
    fun o i e => ((motion d o _ _ _).mp (advance d o a i)).1 e.2,
    fun o i e => ((motion d o _ _ _).mp (advance d o a i)).2 e.2,
    ?_, fun o i e => (arrival d o a _ (h o) i e).1,
    fun o i j e => (arrival d o a _ (h o) i e).2 j,?_⟩
  · intro o i j u h'
    have inj := List.nodup_iff_injective_get.mp (hd.2 o)
    have eq : ((d.calls o).map Prod.snd).length = (d.calls o).length := List.length_map _ _
    have e : (Fin.cast eq.symm j) = Fin.cast eq.symm u := by
      apply inj
      simpa using h'.2.2.2.2
    have g := congrArg Fin.val e
    exact Fin.ext g
  · intro o
    obtain ⟨u,v,w,z⟩ := h o
    have endpos (k : ℕ) (he : k+1=m o) :
        (Run d o a (m o)).pos=d.depot ∧ (Run d o a (m o)).pending=∅ ∧
          (Run d o a (m o)).newCalls=∅ := by
      have e : k < m o := by omega
      have mark := ((arrival d o a _ (h o) k e).1).mp he
      rw [←he]
      refine ⟨mark.1,mark.2.1,?_⟩
      rw [Run]
      simp [Advance,(z k e).mp he]
    exact ⟨u,v,endpos (m o-1) (by omega)⟩
def score (a : Plan p) (m : O p → ℕ) :=
  ∑ o, d.probability o * ∑ i in Finset.range (m o+1),
    ((a i (Run d o a i)).accept.card:ℝ)
theorem amount (a : Plan p) (t : Trace p) (m : O p → ℕ)
    (h : (submitted p).feasible d (a,t,m)) :
    (submitted p).value d (a,t,m)=score d a m := by
  obtain ⟨e,w⟩ := back d a t m h
  simp only [submitted,score,Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro o _
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun i => if i ≤ m o then ((a i (t o i)).accept.card:ℝ) else 0),← Finset.sum_filter]
  have eq : (Finset.range (p.epochBound+1)).filter (fun i => i ≤ m o) =
      Finset.range (m o+1) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    have u := (e o).2.1
    omega
  rw [eq]
  apply Finset.sum_congr rfl
  intro i hi
  rw [w o i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
-- Reference from the printed (4) and policy class X_0,...,X_K.
-- The terminal ordinary action is tested, never executed.
def original (p : GParam) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p × (O p → ℕ)
  accepts := Admissible
  feasible := fun d x => Valid d x.1 x.2
  observe := fun _ x => x.1
  value := fun d x => score d x.1 x.2
  sense := .max
end Journey
open Journey
theorem effective (p : GParam) : PlanGraph.Equivalent (original p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers (a:=original p) (b:=submitted p) rfl
  · rintro d hd ⟨a,m⟩ h
    have e := fwd d hd a m h
    exact ⟨_,e,rfl,amount d a _ m e⟩
  · rintro d hd ⟨a,t,m⟩ h
    exact ⟨(a,m),(back d a t m h).1,rfl,(amount d a t m h).symm⟩
end
#print axioms Journey.public
#print axioms Journey.transition
#print axioms Journey.back
#print axioms Journey.fwd
#print axioms Journey.amount
#print axioms effective

#check effective

#check Journey.public
#check Journey.transition
#check Journey.back
#check Journey.fwd
#check Journey.amount
#check effective
