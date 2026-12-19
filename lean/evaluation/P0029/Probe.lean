import Reference
namespace Probe
open Contract Pilot
abbrev p : Parameter := ⟨integers, 1, 1, 1⟩
def d : Data p where
  size := fun _ _ => 1
  capacity := fun _ => 1
  opening := fun _ => (5 : Int)
  assignmentFee := fun _ _ => (2 : Int)
  prob := fun _ => 1
  bigM := fun _ _ => 1
  epsilon := 0
  validM := True
def x : Decision p := ⟨fun _ => 0, fun _ _ => 0, fun _ _ => 1⟩
def assignedClosed : Decision p := ⟨fun _ => 0, fun _ _ => 1, fun _ _ => 1⟩
theorem validBound : ∀ j t, sum 1 (fun i => d.size i t) ≤ d.bigM j t := by
  intro _ _
  exact (by decide : (0 : Int) + 1 ≤ 1)
theorem absent (fee : Int) : ¬ ModelJudge.Attains (asModel p (Reference.model p)) d
    (x.opened,x.assigned) fee := by
  rintro ⟨_, r, hf, hp, _⟩
  have same : r.assigned = x.assigned := congrArg Prod.snd hp
  have assigned := hf.2.1 (0 : Fin 1)
  change sum 1 (fun j => r.assigned (0 : Fin 1) j) = (1 : Int) at assigned
  rw [same] at assigned
  exact (by decide : sum 1 (fun j => x.assigned (0 : Fin 1) j) ≠ (1 : Int)) assigned
end Probe
