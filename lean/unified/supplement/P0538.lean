import Submission
import PlanGraph
set_option linter.unusedVariables false
set_option maxRecDepth 3600
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 3000000
variable {p : Parameter} (d : Input p) (a : p.Hist → Fin p.nActA → ℝ) (b : p.Hist → Fin p.nActB → ℝ)
private def H : Nat → p.Hist → Fin p.nState → ℝ :=
  Nat.rec (motive := fun _ => p.Hist → Fin p.nState → ℝ) (fun _ _ => 0)
    (fun _ f h s => ∑ i, ∑ j, (a h i * b h j) * (d.reward s i j +
      ∑ t, d.transition s i j t * f (d.appendPair h i j) t))
private def T : Nat → Fin p.nState → p.Hist → ℝ :=
  Nat.rec (motive := fun _ => Fin p.nState → p.Hist → ℝ) (fun _ _ => 0)
    (fun _ f s h => ∑ i, ∑ j, (a h i * b h j) * (d.reward s i j +
      ∑ t, d.transition s i j t * f t (d.appendPair h i j)))
private theorem swap (n : Nat) (h : p.Hist) (s : Fin p.nState) : H d a b n h s = T d a b n s h := by
  induction n generalizing h s with
  | zero => rfl
  | succ n ih =>
    simp only [H,T] at ih ⊢
    simp only [ih]
private theorem fee (n : Nat) :
    (∑ s, d.initial s * H d a b n d.emptyHist s) / (n:ℝ) =
    (∑ s, d.initial s * T d a b n s d.emptyHist) / (n:ℝ) := by simp only [swap]
private theorem sameBusiness (q : Parameter) :
    PlanGraph.Equivalent (model q) (submitted q) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro data _ x hx
    refine ⟨x, ⟨hx.1, ?_⟩, rfl, rfl⟩
    intro e he
    obtain ⟨u,v,k,hu,hv,hk,w⟩ := hx.2 e he
    refine ⟨u,v,k,hu,hv,hk,?_⟩
    intro n hn
    exact ⟨fun y hy => LE.le.trans_eq ((w n hn).1 y hy) (fee data u y n),
      fun z hz => (fee data z v n).symm.trans_le ((w n hn).2 z hz)⟩
  · intro data _ x hx
    refine ⟨x, ⟨hx.1, ?_⟩, rfl, rfl⟩
    intro e he
    obtain ⟨u,v,k,hu,hv,hk,w⟩ := hx.2 e he
    refine ⟨u,v,k,hu,hv,hk,?_⟩
    intro n hn
    exact ⟨fun y hy => LE.le.trans_eq ((w n hn).1 y hy) (fee data u y n).symm,
      fun z hz => (fee data z v n).trans_le ((w n hn).2 z hz)⟩
end

theorem verified : ∀ p : WholeReference.Parameter, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := sameBusiness
#print axioms verified
