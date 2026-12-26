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
namespace Ports
set_option maxHeartbeats 3800000
-- The raw submitted profile q(i,p,a) uses a = 1,...,h. The reference indexes it from 0.
def oneBased {p : GParam} (d : GInput p) : GInput p :=
  {d with upper := fun i j t => d.upper i j (t-1), lower := fun i j t => d.lower i j (t-1)}
theorem restores {p : GParam} (d : GInput p) (i : Ship p) (j : Pattern i) (t : ℕ) :
    (oneBased d).upper i j (t+1) = d.upper i j t ∧
    (oneBased d).lower i j (t+1) = d.lower i j t := by simp [oneBased]
def converted (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) where
  Raw := fun _ => GPlan p
  accepts := fun d => (submitted p).accepts (oneBased d)
  feasible := fun d x => (submitted p).feasible (oneBased d) x
  observe := fun d x => (submitted p).observe (oneBased d) x
  value := fun d x => (submitted p).value (oneBased d) x
  sense := (submitted p).sense
theorem allStages {α : Type} (P : Option α → Prop) : (∀ i, P i) ↔ P none ∧ ∀ j, P (some j) := by
  constructor
  · exact fun h => ⟨h _,fun _ => h _⟩
  · rintro ⟨a,b⟩ (_|i)
    · exact a
    · exact b i
theorem endIndex (n h : ℕ) : n+1+h-1=n+h := by omega
theorem cover (t n h : ℕ) : (t+1 < n+1+h) ↔ (t+1 ≤ n+h) := by omega
theorem offset (t n : ℕ) : (t+1-(n+1))+1-1=t-n := by omega
theorem gap (u l g : ℕ) : |(u : ℝ) - (l : ℝ)| ≤ g ↔ u ≤ l+g ∧ l ≤ u+g := by
  rw [abs_le]
  have a : u ≤ l+g ↔ (u:ℝ) ≤ (l:ℝ)+g := by norm_cast
  have b : l ≤ u+g ↔ (l:ℝ) ≤ (u:ℝ)+g := by norm_cast
  rw [a,b]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
theorem rows (p : GParam) (d : GInput p) (x : GPlan p) :
    (gold p).feasible d x ↔ (converted p).feasible d x := by
  simp only [gold, WholeReference.model, feasible, cranes, yardRows, present, finish, start,
    converted,submitted,oneBased,endIndex,cover,offset,decide_eq_true_eq,
    show ((∑ i, x.dedicated i : ℕ) : ℝ) = ∑ i, (x.dedicated i:ℝ) from by norm_cast,
    ge_iff_le,le_min_iff,gap,allStages]
  constructor
  · rintro ⟨bounds,base,newA,berth,crane,n,yd,dev,delay,yard,sz⟩
    refine ⟨fun i => ⟨(base i).1,⟨(bounds i).1,(base i).2⟩,fun s => ⟨newA i s,(bounds i).2 s⟩⟩,
      berth,crane,n,yd,?_,delay,?_,?_,?_,sz⟩
    · intro i
      obtain ⟨a,b,c,e⟩ := dev i
      exact ⟨a,c,b,e⟩
    · intro i s
      exact ⟨(yard i s).1,(yard i s).2.1⟩
    · intro i s
      obtain ⟨_,_,a,b,c,e,_⟩ := yard i s
      exact ⟨a,e,b,c⟩
    · exact fun i s => (yard i s).2.2.2.2.2.2
  · rintro ⟨times,berth,crane,n,yd,dev,delay,br,own,sh,sz⟩
    refine ⟨fun i => ⟨(times i).2.1.1,fun s => ((times i).2.2 s).2⟩,
      fun i => ⟨(times i).1,(times i).2.1.2⟩,fun i s => ((times i).2.2 s).1,
      berth,crane,n,yd,?_,delay,?_,sz⟩
    · intro i
      obtain ⟨a,b,c,e⟩ := dev i
      exact ⟨a,c,b,e⟩
    · intro i s
      obtain ⟨a,b,c,e⟩ := own i s
      exact ⟨(br i s).1,(br i s).2,a,c,e,b,sh i s⟩
end Ports
theorem fullClaim : ∀ p, PlanGraph.Equivalent (gold p) (Ports.converted p) := by
  intro p
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d _ x h => ⟨x,(Ports.rows p d x).mp h,rfl,rfl⟩
  · exact fun d _ x h => ⟨x,(Ports.rows p d x).mpr h,rfl,rfl⟩
end
#print axioms Ports.restores
#print axioms Ports.rows
#print axioms fullClaim

#check Ports.restores
#check Ports.rows
#check fullClaim
