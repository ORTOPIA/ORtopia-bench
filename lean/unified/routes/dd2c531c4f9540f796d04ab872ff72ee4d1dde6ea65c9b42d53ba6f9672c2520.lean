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
namespace SignalHistory
variable {p : GParam}
abbrev Agent (p : GParam) := Fin p.nAgent
abbrev Signal (p : GParam) := Fin p.nSignal
abbrev State (p : GParam) := Fin p.nState
abbrev Histories (p : GParam) := Agent p → p.Hist

def localHistory (d : GInput p) (i : Agent p) (h : p.Hist) : Prop :=
  ∃ l : List (Signal p), (∀ a ∈ l, d.signalOf i a) ∧ l.foldl d.appendSignal d.emptyHist = h

/-- The same plan is read on every locally legal history, even ones of
probability zero. Only out-of-alphabet coordinates need a total extension. -/
def total (d : GInput p) (x : GPlan p) : GPlan p :=
  ⟨fun i h => if d.allowed i (x.localRule i h) then x.localRule i h else x.localRule i d.emptyHist⟩
def output (p : GParam) := {submitted p with observe := fun d x => total (p:=p) d x}

theorem agree {d : GInput p} {x : GPlan p} (hx : (submitted p).feasible d x)
    (i : Agent p) (h : p.Hist) (hh : localHistory d i h) :
    (total d x).localRule i h = x.localRule i h := by
  rcases hh with ⟨l,hl,rfl⟩
  exact if_pos (hx i l hl)

theorem next {d : GInput p} (hd : (gold p).accepts d) (j : Fin p.nJoint)
    (i : Agent p) (h : p.Hist) (hh : localHistory d i h) :
    localHistory d i (d.appendSignal h (d.component j i)) := by
  obtain ⟨l,hl,rfl⟩ := hh
  refine ⟨l ++ [d.component j i],?_,?_⟩
  · intro s hs
    rcases List.mem_append.mp hs with mem|last
    · exact hl s mem
    · have eq : s = d.component j i := by simpa using last
      exact eq.symm ▸ hd.2.2.2.2.1 j i
  · rw [List.foldl_append]; rfl

def run (d : GInput p) (x : GPlan p) : Nat → State p → Histories p → ℝ :=
  Nat.rec (motive := fun _ => State p → Histories p → ℝ) (fun _ _ => 0)
    (fun _ recF s h =>
       let a := fun i => x.localRule i (h i)
       ∑ u, d.transition s a u * (d.reward s a u +
         ∑ j, d.observation s a u j * recF u (fun i => d.appendSignal (h i) (d.component j i))))

theorem consistent {d : GInput p} (hd : (gold p).accepts d) {x : GPlan p}
    (hx : (submitted p).feasible d x) (n : Nat) (s : State p) (h : Histories p)
    (hh : ∀ i, localHistory d i (h i)) :
    run d (total d x) n s h = run d x n s h := by
  induction n generalizing s h with
  | zero => rfl
  | succ n ih =>
    have e : (fun i => (total d x).localRule i (h i)) = fun i => x.localRule i (h i) :=
      funext (fun i => agree hx i _ (hh i))
    unfold run
    dsimp only
    rw [e]
    apply Finset.sum_congr rfl
    intro u _
    apply congrArg (fun z => d.transition s (fun i => x.localRule i (h i)) u * (d.reward s (fun i => x.localRule i (h i)) u + z))
    apply Finset.sum_congr rfl
    intro j _
    apply congrArg (fun z => d.observation s (fun i => x.localRule i (h i)) u j * z)
    exact ih _ _ (fun i => next hd j i _ (hh i))

theorem fixed {d : GInput p} {x : GPlan p} (hx : (gold p).feasible d x) : total d x = x := by
  have e : (total d x).localRule = x.localRule := funext (fun i => funext (fun h => if_pos (hx i h)))
  change WholeReference.Plan p at x
  cases x
  exact congrArg WholeReference.Plan.mk e

end SignalHistory
theorem effective (p : GParam) : PlanGraph.Equivalent (gold p) (SignalHistory.output p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d _ x hx
    exact ⟨x, fun i l _ => hx i _,SignalHistory.fixed (d:=d) (x:=x) hx, rfl⟩
  · intro d hd x hx
    refine ⟨SignalHistory.total (p:=p) d x,?_,rfl,?_⟩
    · intro i h
      simp only [SignalHistory.total]
      split
      · assumption
      · exact hx i [] (by simp)
    · exact SignalHistory.consistent hd (x:=x) hx d.horizon d.initial (fun _ => d.emptyHist)
        (fun _ => ⟨[], by simp, rfl⟩)
end
#print axioms effective

#check effective

#check effective
