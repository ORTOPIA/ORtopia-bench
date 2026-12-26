import Submission
open WholeReference
theorem trajectory {p} (d : Input p) (π : Plan p) (ω : p.Shock) :
    candidateFlow d π ω = trace d π ω := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [candidateFlow, trace, ih]
    rfl
theorem allTimes {p} (d : Input p) (π : Plan p) (t : Nat) :
    submittedStep d π t = pathCost d π t := by
  funext ω
  unfold submittedStep pathCost
  rw [trajectory]
  rfl
#print axioms trajectory
#print axioms allTimes
theorem allPolicies (p : Parameter) :
    ModelJudge.Equivalent (model p) (submitted p) := by
  have hf : ∀ (d : Input p) (π : Plan p), (model p).feasible d π ↔ (submitted p).feasible d π :=
    fun d π => by simp only [model,admissible,submitted,trajectory]
  have hv : ∀ (d : Input p) (π : Plan p), (model p).value d π = (submitted p).value d π :=
    fun d π => by
      simp only [model, submitted]
      apply congrArg total
      funext t
      unfold cost
      have e := allTimes d π t
      rw [e]
  refine ModelJudge.equivalentOfTransfers rfl (fun _ => Iff.rfl) ?_ ?_
  · exact fun d _ π h => ⟨π,(hf d π).mp h,rfl,(hv d π).symm⟩
  · exact fun d _ π h => ⟨π,(hf d π).mpr h,rfl,hv d π⟩
#print axioms allPolicies
