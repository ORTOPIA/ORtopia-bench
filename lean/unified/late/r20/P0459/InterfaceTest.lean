import Submission
open WholeReference
set_option autoImplicit false
noncomputable section

def instant {p : Parameter} (d : Input p) : Input p :=
  {d with mode := .general, stop := fun _ _ => true}
theorem initialTermination {p : Parameter} (d : Input p) (π : Plan p) (ω : p.Sample) :
    (trace (instant d) π ω 0).terminal = true ∧ active (instant d) π ω 0 ∧ ¬ active (instant d) π ω 1 := by
  refine ⟨rfl, fun j h => False.elim (Nat.not_lt_zero j h), ?_⟩
  intro h
  have impossible : true = false := h 0 (by decide)
  contradiction
theorem noTerminalCutoff {p : Parameter} (d : Input p) (π : Plan p) :
    (model p).value d π = (submitted p).value d π := rfl
end
