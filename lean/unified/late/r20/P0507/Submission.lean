import WholeReference
import InputContract
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
open scoped BigOperators
def submittedDiffusion (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) where
  Raw := fun d => (GPlan p)
  accepts := fun _ => True
  feasible := fun d x => (((Diffusion.Input.measurable d) (Diffusion.Plan.service x)) ∧ (∀ v94 : ((Fin (Diffusion.Parameter.nClass p)) → (ℝ)), ((∀ v101 : (Fin (Diffusion.Parameter.nClass p)), (((Diffusion.Plan.service x) v94 v101) ≤ (v94 v101))) ∧ ((∑ v115 : (Fin (Diffusion.Parameter.nClass p)), ((Diffusion.Plan.service x) v94 v115)) = (min ((0) : (ℝ)) (∑ v128 : (Fin (Diffusion.Parameter.nClass p)), (v94 v128)))))))
  observe := fun d x => x
  value := fun d x => ((Diffusion.Input.expect d) (fun v139 : (Diffusion.Parameter.Omega p) => ((Diffusion.Input.integral d) (fun v145 : (ℝ) => ((Real.exp (- ((Diffusion.Input.discount d) * v145))) * (∑ v154 : (Fin (Diffusion.Parameter.nClass p)), ((((Diffusion.Input.holding d) v154) + (((Diffusion.Input.abandon d) v154) * ((Diffusion.Input.penalty d) v154))) * ((((Diffusion.Input.trajectory d) (Diffusion.Input.initial d) (fun v180 : (Fin (Diffusion.Parameter.nClass p)) => (Real.sqrt ((((2) : (ℝ)) * ((Diffusion.Input.mu d) v180)) * ((Diffusion.Input.share d) v180)))) (fun v198 : ((Fin (Diffusion.Parameter.nClass p)) → (ℝ)) => (fun v204 : (Fin (Diffusion.Parameter.nClass p)) => (((- ((Diffusion.Input.theta d) * ((Diffusion.Input.mu d) v204))) - (((Diffusion.Input.abandon d) v204) * ((v198 v204) - ((Diffusion.Plan.service x) v198 v204)))) - (((Diffusion.Input.mu d) v204) * ((Diffusion.Plan.service x) v198 v204))))) v139 v145) v154) - ((Diffusion.Plan.service x) ((Diffusion.Input.trajectory d) (Diffusion.Input.initial d) (fun v253 : (Fin (Diffusion.Parameter.nClass p)) => (Real.sqrt ((((2) : (ℝ)) * ((Diffusion.Input.mu d) v253)) * ((Diffusion.Input.share d) v253)))) (fun v271 : ((Fin (Diffusion.Parameter.nClass p)) → (ℝ)) => (fun v277 : (Fin (Diffusion.Parameter.nClass p)) => (((- ((Diffusion.Input.theta d) * ((Diffusion.Input.mu d) v277))) - (((Diffusion.Input.abandon d) v277) * ((v271 v277) - ((Diffusion.Plan.service x) v271 v277)))) - (((Diffusion.Input.mu d) v277) * ((Diffusion.Plan.service x) v271 v277))))) v139 v145) v154)))))))))
  sense := ModelJudge.Sense.min
end

namespace Queue
open scoped BigOperators
noncomputable section
-- Discount each arrival/departure probability using the waiting-time transform.
def candidateTrunc {m : Nat} (d : Data m) (π : Policy m) : Nat → State m → ℝ
  | 0, _ => 0
  | n+1, q =>
    let a := π q
    let R := rate d q a
    waiting d q a / (d.discount + R) +
      ∑ i, (arrival d i / (d.discount + R) * candidateTrunc d π n (up q i)
        + if q i = 0 then 0 else departure d q a i / (d.discount + R) * candidateTrunc d π n (down q i))
def candidate (m : Nat) : ModelJudge.Model (Data m) (Policy m) ENNReal where
  Raw := fun _ => Policy m
  accepts := accepts
  feasible := fun d k => ∀ q : State m,
    (∀ i, k q i ≤ q i) ∧ (∑ i, k q i) = min d.servers (∑ i, q i)
  observe := fun _ k => k
  value := fun d k => ⨆ n : Nat, ENNReal.ofReal (candidateTrunc d k n d.start)
  sense := .min
end
end Queue
noncomputable def submitted (p : WholeReference.Parameter) :=
  WholeReference.combine p (submittedDiffusion p) (Queue.candidate p.nClass)
