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
open scoped BigOperators
namespace Shuttle
set_option maxHeartbeats 6800000
variable {p : GParam}
-- H is one scalar per idle or dwelling bus. For an idle bus it is the historical terminal arrival.
def historyMap (d : GInput p) : GInput p := {d with history := fun b i => if d.state b = .idle then d.history b (Fin.last p.extraStops) else d.history b i}
-- The submitted declaration of Psi is nonnegative even when there are no groups.
def manuscript (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) where
  Raw := fun _ => GPlan p
  accepts := fun d => (submitted p).accepts (historyMap d)
  feasible := fun d x => 0 ≤ x.waitBound ∧ (submitted p).feasible (historyMap d) x
  observe := fun d x => (submitted p).observe (historyMap d) x
  value := fun d x => (submitted p).value (historyMap d) x
  sense := (submitted p).sense
theorem initialIndex (d : GInput p) (b : Bus p) (k : Trip p) (i : Stop p) :
    (i.val ≥ if d.state b = .idle ∨ ¬k=0 then 0 else (d.position b).val) ↔
    firstStop d b k ≤ i := by
  by_cases u : d.state b = .idle <;> by_cases v : k=0 <;>
    simp only [firstStop,ne_eq,u,v,not_true_eq_false,not_false_eq_true,or_true,true_or,or_false,
      false_or,true_and,false_and,and_true,and_false,ite_true,ite_false] <;> rfl
theorem notIdle : (State.dwelling = State.idle) ↔ False := by simp
theorem normal (d : GInput p) (b : Bus p) (k : Trip p) (i : Stop p) :
    (firstStop d b k ≤ i ∧ ¬(d.state b = .dwelling ∧ k=0 ∧ i=d.position b)) ↔
    (firstStop d b k ≤ i ∧ (k ≠ 0 ∨ d.state b ≠ .dwelling ∨ firstStop d b k < i)) := by
  by_cases v : k=0
  · by_cases u : d.state b= .dwelling
    · simp only [firstStop,u,v,ne_eq,notIdle,not_false_eq_true,true_and,ite_true,
        not_true_eq_false,false_or]
      constructor
      · exact fun h => ⟨h.1,lt_of_le_of_ne h.1 (Ne.symm h.2)⟩
      · exact fun h => ⟨h.1,Ne.symm (ne_of_lt h.2)⟩
    · simp [u]
  · simp [v]
theorem toPair {α β : Type} (x : α × β) (a : α) (b : β) :
    (x.1=a ∧ x.2=b) ↔ x=(a,b) := by exact ⟨fun h => Prod.ext h.1 h.2,fun e => by rw [e];exact ⟨rfl,rfl⟩⟩
theorem valZ (k : Trip p) : k.val=0 ↔ k=0 := ⟨fun h => Fin.ext h,fun h => by rw [h];rfl⟩
theorem flip (d : GInput p) (g : Group p) (i : Stop p) :
    (i=d.origin g ↔ d.origin g=i) ∧ (i=d.destination g ↔ d.destination g=i) :=
  ⟨eq_comm,eq_comm⟩
theorem before (d : GInput p) (x : GPlan p) :
    (gold p).feasible d x ↔ (manuscript p).feasible d x := by
  simp only [gold,WholeReference.model,feasible,station,manuscript,submitted,historyMap,
    initialIndex, valZ, normal, toPair,board,exits, Bool.true_eq_false,or_true,true_or,false_or,true_and,
    and_true, and_assoc, fun g i => (flip d g i).1,fun g i => (flip d g i).2]
  constructor
  · rintro ⟨wait,gp,init,st,ends,loads,speed,next,win⟩
    refine ⟨wait,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,ends,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro g b k h
      have a := (gp g).2.2.1
      rw [h] at a
      exact a
    · intro g h
      have a := (gp g).2.2.2
      cases e : d.onboard g with
      | none => exact (h e).elim
      | some j => rw [e] at a;exact ⟨congrArg some a.1.symm,a.2⟩
    · intro g
      refine ⟨(gp g).1,(gp g).2.1,wait,fun h => ?_⟩
      have a := (gp g).2.2.2
      rw [h] at a
      exact ⟨sub_nonneg.mpr a.1,a.2.1⟩
    · exact fun b k l eq => (next b k l eq.symm).1
    · exact fun b k h => (win b k h.1).1 h.2
    · intro b ne
      have a := init b
      unfold initial at a
      cases e : d.state b <;> rw [e] at a
      · exact (ne e).elim
      · exact a.1
      · exact a.1
    · rintro b k g ⟨k0,ne,onb,lt⟩ h
      have a := (gp g).2.2.2
      rw [onb] at a
      have aux := a.2.2
      rw [h] at aux
      exact not_lt_of_ge (aux k0 ne) lt
    · intro b e
      have a := init b
      simp only [initial,e,ite_true] at a ⊢
      exact a
    · intro b e
      have a := init b
      simp only [initial,e] at a
      exact a.2
    · rintro b k ⟨e,rfl⟩
      have a := init b
      simp only [initial,e,board,exits,or_true,true_or,and_true,and_assoc,notIdle,ite_false] at a ⊢
      exact a.2
    · exact fun b k i j h => loads b k j i h.1 h.2
    · intro b k i
      obtain ⟨a,c,e,f,g,_⟩ := st b k i
      exact ⟨a,c,e,f,g⟩
    · exact fun b k h => (win b k h).2
    · exact fun b k l eq => (next b k l eq.symm).2
    · intro b k i h
      obtain ⟨a,c,e,f,g⟩ := (st b k i).2.2.2.2.2.1 h.1 h.2
      exact ⟨a,c,e,g,f⟩
    · exact fun b k i j h => speed b k i j h.2.symm h.1
    · exact fun b k i g h => ((st b k i).2.2.2.2.2.2 h.2 g).1 h.1
    · exact fun b k i g h => ((st b k i).2.2.2.2.2.2 h g).2
  · rintro ⟨wait,active,old,dataA,nt,nonempty,start,passed,idle,trav,stay,ends,loads,domain,window,turn,dwell,speed,pick,drop⟩
    refine ⟨wait,?_,?_,?_,ends,fun b k i j eq hi => loads b k j i ⟨eq,hi⟩,
      fun b k i j eq hi => speed b k i j ⟨hi,eq.symm⟩,
      fun b k l eq => ⟨nt b k l eq.symm,turn b k l eq.symm⟩,
      fun b k h => ⟨fun u => nonempty b k ⟨h,u⟩,window b k h⟩⟩
    · intro g
      obtain ⟨a,c,_,new⟩ := dataA g
      refine ⟨a,c,active g _ _ rfl,?_⟩
      cases e : d.onboard g with
      | some j =>
        obtain ⟨h,t,l⟩ := old g (by simp [e])
        rw [e] at h
        exact ⟨(Option.some.inj h).symm,t,l⟩
      | none =>
        refine ⟨sub_nonneg.mp (new e).1,(new e).2,?_⟩
        intro z ne
        exact le_of_not_gt (fun lt => passed _ _ g ⟨z,ne,e,lt⟩ rfl)
    · intro b
      unfold initial
      cases e : d.state b
      · simpa only [e,ite_true] using idle b e
      · have a := stay b 0 ⟨e,rfl⟩
        simp only [e,notIdle,ite_false] at a
        simp only [board,exits,true_or,and_true,and_assoc]
        exact ⟨start b (by simp [e]),a⟩
      · exact ⟨start b (by simp [e]),trav b e⟩
    · intro b k i
      obtain ⟨a,c,e,f,g⟩ := domain b k i
      refine ⟨a,c,e,f,g,?_,fun h j => ⟨fun w => pick b k i j ⟨w,h⟩,drop b k i j h⟩⟩
      intro w h
      obtain ⟨u,v,y,z,t⟩ := dwell b k i ⟨w,h⟩
      exact ⟨u,v,y,t,z⟩
end Shuttle
theorem fullClaim : ∀ p, PlanGraph.Equivalent (gold p) (Shuttle.manuscript p) := by
  intro p
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d _ x h => ⟨x,(Shuttle.before d x).mp h,rfl,rfl⟩
  · exact fun d _ x h => ⟨x,(Shuttle.before d x).mpr h,rfl,rfl⟩
end
#print axioms Shuttle.normal
#print axioms Shuttle.before
#print axioms fullClaim

#check Shuttle.normal
#check Shuttle.before
#check fullClaim
