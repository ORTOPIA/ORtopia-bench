import Submission
import PlanGraph
set_option linter.unusedVariables false
set_option maxRecDepth 3600
namespace HistoryRecovery
open WholeReference
open scoped BigOperators
open Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {p : Parameter} (d : Input p)
def usable (i : Fin p.nAgent) (h : p.Hist) : Prop :=
  ∀ P : p.Hist → Prop, P d.emptyHist ∧
    (∀ a b, P a ∧ d.signalOf i b → P (d.appendSignal a b)) → P h

def canon (x : Plan p) : Plan p :=
  ⟨fun i h => if usable d i h then x.localRule i h else x.localRule i d.emptyHist⟩

theorem atStart (i : Fin p.nAgent) : usable d i d.emptyHist := fun _ hp => hp.1

theorem canonicalLegal (x : Plan p) (hx : (model p).feasible d x) :
    (submitted p).feasible d (canon d x) := by
  constructor
  · intro i h
    by_cases v : usable d i h
    · simpa only [canon, if_pos v] using hx i h
    · simpa only [canon, if_neg v] using hx i d.emptyHist
  · intro i h hn
    change ¬ usable d i h at hn
    simp only [canon, if_neg hn, if_pos (atStart d i)]

def total (x : Plan p) : Nat → Fin p.nState → (Fin p.nAgent → p.Hist) → ℝ :=
  Nat.rec (motive := fun _ => Fin p.nState → (Fin p.nAgent → p.Hist) → ℝ)
    (fun _ _ => 0)
    (fun _ prev s h => ∑ t, d.transition s (fun i => x.localRule i (h i)) t *
      (d.reward s (fun i => x.localRule i (h i)) t +
        ∑ j, d.observation s (fun i => x.localRule i (h i)) t j *
          prev t (fun i => d.appendSignal (h i) (d.component j i))))

theorem stable (hd : (model p).accepts d) (x : Plan p) (n : Nat)
    (s : Fin p.nState) (h : Fin p.nAgent → p.Hist) (hh : ∀ i, usable d i (h i)) :
    total d (canon d x) n s h = total d x n s h := by
  induction n generalizing s h with
  | zero => rfl
  | succ n ih =>
    have a : (fun i => (canon d x).localRule i (h i)) = (fun i => x.localRule i (h i)) := by
      funext i
      exact if_pos (hh i)
    have nxt (j : Fin p.nJoint) (i : Fin p.nAgent) :
        usable d i (d.appendSignal (h i) (d.component j i)) :=
      fun P hr => hr.2 _ _ ⟨hh i P hr,hd.2.2.2.2.1 j i⟩
    have step (t : Fin p.nState) (j : Fin p.nJoint) :
        total d (canon d x) n t (fun i => d.appendSignal (h i) (d.component j i)) =
        total d x n t (fun i => d.appendSignal (h i) (d.component j i)) :=
      ih t _ (nxt j)
    simp only [total] at step ⊢
    simp only [a,step]

def publicModel (p : Parameter) :=
  { model p with observe := fun d x => canon d x }

theorem verified : ∀ p : Parameter, PlanGraph.Equivalent (publicModel p) (submitted p) := by
  intro q
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x hx
    exact ⟨canon d x, canonicalLegal d x hx, rfl,
      stable d hd x d.horizon d.initial (fun _ => d.emptyHist) (atStart d)⟩
  · intro d hd x hx
    refine ⟨x,hx.1,?_,rfl⟩
    change canon d x = x
    change Plan q at x
    cases x with
    | mk f =>
      unfold canon
      congr 1
      funext i h
      by_cases v : usable d i h
      · exact if_pos v
      · exact (if_neg v).trans (hx.2 i h v).symm

#print axioms verified
#print axioms stable
end
end HistoryRecovery
