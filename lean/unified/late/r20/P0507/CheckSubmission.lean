import PlanGraph
import PlanGraph
import Submission
import Mathlib.Tactic.Ring
open Queue
open scoped BigOperators
theorem costRecurrences {m} (d : Data m) (π : Policy m) (n : Nat) (q : State m) :
    stopped d π n q = candidateTrunc d π n q := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    simp only [stopped, candidateTrunc, add_div, Finset.sum_div, ih]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases e : q i = 0
    · simp [e]; ring
    · simp [e,Nat.pos_of_ne_zero e]; ring
theorem finiteComparison (m : Nat) : ModelJudge.Equivalent (finite m) (candidate m) := by
  refine ModelJudge.equivalentOfTransfers rfl (fun _ => Iff.rfl) ?_ ?_
  · intro d hd π h
    refine ⟨π,h,rfl,?_⟩
    simp [finite,candidate,costRecurrences]
  · intro d hd π h
    refine ⟨π,h,rfl,?_⟩
    simp [finite,candidate,costRecurrences]
#print axioms finiteComparison
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 6400
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := Diffusion.model p
namespace TimeIntegral
variable {p : GParam}
theorem feas (d : GInput p) (x : GPlan p) :
    (gold p).feasible d x ↔ (submittedDiffusion p).feasible d x := by
  simp only [gold, Diffusion.model, submittedDiffusion, min_comm]
  <;> rfl

theorem cost (d : GInput p) (x : GPlan p) :
    (gold p).value d x = (submittedDiffusion p).value d x := by
  simp only [gold, Diffusion.model, submittedDiffusion, neg_mul]
  <;> rfl
end TimeIntegral


end
theorem compared (p : WholeReference.Parameter) :
    PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  refine ⟨rfl,?_⟩
  intro d hd x v
  cases d with
  | inl d =>
    constructor
    · rintro ⟨π,h,rfl,rfl⟩
      exact ⟨π, (TimeIntegral.feas d π).mp h, rfl, congrArg Sum.inl (TimeIntegral.cost d π).symm⟩
    · rintro ⟨π,h,rfl,rfl⟩
      exact ⟨π, (TimeIntegral.feas d π).mpr h, rfl, congrArg Sum.inl (TimeIntegral.cost d π)⟩
  | inr d =>
    have hv (π : Queue.Policy p.nClass) : (Queue.finite p.nClass).value d π = (Queue.candidate p.nClass).value d π := by
      simp [Queue.finite,Queue.candidate,costRecurrences]
    constructor
    · rintro ⟨π,h,rfl,rfl⟩
      exact ⟨π,h,rfl,congrArg Sum.inr (hv π).symm⟩
    · rintro ⟨π,h,rfl,rfl⟩
      exact ⟨π,h,rfl,congrArg Sum.inr (hv π)⟩
#print axioms compared
