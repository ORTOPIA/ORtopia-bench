import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 3800
namespace TwoNodes
abbrev p : Parameter := ⟨2,1⟩
def d : Input p := ⟨[(0,1)],fun _ => 0,fun w => if w 0 && w 1 then .finite ((1:Nat):ℝ) else .top⟩
def x : Plan p := ⟨fun i => decide (i.val = 0),fun i => decide (i.val = 1),fun _ => false⟩
def side (a b : Bool) (i : Vertex p) : Bool := if i.val = 0 then a else b
lemma bits (w : Vertex p → Bool) : ∃ a b, w = side a b := by
  refine ⟨w 0,w 1,?_⟩
  funext i
  fin_cases i <;> rfl
theorem diff : ¬ PlanGraph.Equivalent (model p) (submitted p) := by
  refine PlanGraph.refOnly d x ?_ ?_ ?_
  · refine ⟨by decide,by decide,?_⟩
    rintro w ⟨i,j,h,hi,hj⟩
    have hw : w 0 = true ∧ w 1 = true := by
      fin_cases i <;> fin_cases j <;> first | exact ⟨hi,hj⟩ | exact ⟨hj,hi⟩ | exact False.elim (h rfl)
    obtain ⟨a,b,rfl⟩ := bits w
    have ha : a = true := hw.1
    have hb : b = true := hw.2
    subst a; subst b
    refine ⟨side true false,⟨⟨0,rfl,rfl⟩,⟨1,rfl,rfl⟩⟩,rfl,?_⟩
    intro t ht
    obtain ⟨u,v,rfl⟩ := bits t
    obtain ⟨⟨m,_,hm⟩,⟨n,_,hn⟩⟩ := ht
    cases u <;> cases v <;> first | decide | (fin_cases m <;> contradiction) | (fin_cases n <;> contradiction)
  · refine ⟨⟨by decide,by decide,?_,by decide,?_,?_⟩,?_,?_,?_⟩
    · intro c; fin_cases c; decide
    · intro w; obtain ⟨a,b,rfl⟩ := bits w
      cases a <;> cases b <;> decide
    · intro w; obtain ⟨a,b,rfl⟩ := bits w
      cases a <;> cases b <;> intro hl <;> first | decide | contradiction
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i <;> decide
    · intro e he
      have he' : e ∈ ([(0,1)] : List (Edge p)) := he
      simp at he'
      subst e
      unfold P0435.refEdge
      decide
  · rintro ⟨y,hy,hp,_⟩
    have e : y = x := by
      change y = (model p).observe d x at hp
      rw [hp]
      unfold model
      dsimp only [x]
      have hf : (fun e : Edge p => decide (e ∈ d.edges) && false) = fun _ => false := by
        funext e
        exact Bool.and_false _
      rw [hf]
    subst y
    have sz := hy.2.2.2.2.2.2.2.2.2.2.2.2.1
    norm_num [x,p] at sz
end TwoNodes
end
theorem verified : ¬ (∀ p : WholeReference.Parameter, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := fun h => TwoNodes.diff (h _)
#print axioms verified
