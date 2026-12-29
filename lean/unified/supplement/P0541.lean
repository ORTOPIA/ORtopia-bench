import Submission
import PlanGraph
set_option linter.unusedVariables false
set_option maxRecDepth 3600
open WholeReference
noncomputable section
set_option maxHeartbeats 1800000
variable {p : Parameter} (d : Input p) (x : Plan p)
private def compactRec : Nat → p.Hist → p.Hidden → ℝ → ℝ → ℝ :=
  Nat.rec (motive := fun _ => p.Hist → p.Hidden → ℝ → ℝ → ℝ)
    (fun _ _ z _ => z^2) (fun _ f h y z b => d.integrateJoint fun v y' =>
     d.density (d.lastSeen h) y (x.policy h) v y' *
      f (d.appendHistory h (x.policy h) v) y' (z + b*d.cost (d.lastSeen h) y (x.policy h)) (b*d.discount))
private def expandedRec : Nat → p.Visible → p.Hidden → p.Hist → ℝ → ℝ → ℝ :=
  Nat.rec (motive := fun _ => p.Visible → p.Hidden → p.Hist → ℝ → ℝ → ℝ)
    (fun _ _ _ z _ => z^2) (fun _ f v y h z b => d.integrateJoint fun v' y' =>
     d.density v y (x.policy h) v' y' *
      f v' y' (d.appendHistory h (x.policy h) v') (z + b*d.cost v y (x.policy h)) (b*d.discount))
private theorem agreeRec (hd : (model p).accepts d) (n : Nat) (h : p.Hist)
    (y : p.Hidden) (z b : ℝ) :
    compactRec d x n h y z b = expandedRec d x n (d.lastSeen h) y h z b := by
  induction n generalizing h y z b with
  | zero => rfl
  | succ n ih =>
    unfold compactRec expandedRec
    apply congrArg d.integrateJoint
    funext v y'
    apply congrArg (fun a : ℝ => d.density (d.lastSeen h) y (x.policy h) v y' * a)
    have recStep := ih (d.appendHistory h (x.policy h) v) y'
      (z+b*d.cost (d.lastSeen h) y (x.policy h)) (b*d.discount)
    rw [hd.2.2.2.2.2.1 h (x.policy h) v] at recStep
    exact recStep
private theorem sameCost (hd : (model p).accepts d) :
    (model p).value d x = (submitted p).value d x := by
  change sSup (Set.range (fun n => d.expectPrior (fun y => compactRec d x n (d.startHistory d.initial) y 0 1))) =
    sSup (Set.range (fun n => d.expectPrior (fun y => expandedRec d x n d.initial y (d.startHistory d.initial) 0 1)))
  apply congrArg sSup
  apply congrArg Set.range
  funext n
  apply congrArg d.expectPrior
  funext y
  have e := agreeRec d x hd n (d.startHistory d.initial) y 0 1
  rw [hd.2.2.2.2.1 d.initial] at e
  exact e
private theorem sameBusiness (q : Parameter) :
    PlanGraph.Equivalent (model q) (submitted q) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro i hd a h
    exact ⟨a, h, rfl, (sameCost i a hd).symm⟩
  · intro i hd a h
    exact ⟨a, h, rfl, sameCost i a hd⟩
end

theorem verified : ∀ p : WholeReference.Parameter, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := sameBusiness
#print axioms verified
