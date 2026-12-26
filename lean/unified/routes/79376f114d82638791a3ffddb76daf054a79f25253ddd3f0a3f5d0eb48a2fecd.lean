import Seal
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
noncomputable section
namespace R15
open Classical PlanGraph
open scoped BigOperators
open Renewal RenewalMaintenance
theorem lengthLaw {p : Parameter} (e : Environment p) (d : Input p)
    (n : Nat) (w : Severity p) (l : Plan p) (h : run e d n w l) : l.length = n := by
  induction n generalizing w l with
  | zero =>
    rw [run] at h
    rw [h]
    rfl
  | succ n ih =>
    cases l with
    | nil => rw [run] at h; contradiction
    | cons a t =>
      rw [run] at h
      exact congrArg Nat.succ (ih _ _ h.2.2.2)
theorem result (p : GParam) (e : Environment p) :
    Equivalent (corrected p e) (original p e) ∧
    ∀ d x, (corrected p e).feasible d x → x.length = p.days :=
  ⟨effective p e,fun d x h => lengthLaw e d _ d.initial x h⟩
end R15
end
#check R15.result
#print axioms R15.result
