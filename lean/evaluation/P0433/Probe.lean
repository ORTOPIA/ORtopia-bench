import Reference
namespace Probe
open Contract Pilot
abbrev p : Parameter := ⟨integers, 1, 1⟩
def d : Data p := ⟨fun _ _ => 1, fun _ => 1⟩
def x : Decision p := ⟨fun _ => 0⟩

theorem absent (fee : Int) : ¬ ModelJudge.Attains (asModel p (Reference.model p)) d x.selected fee := by
  rintro ⟨_, y, hf, hp, _⟩
  have row := hf.1 (0 : Fin 1)
  change y.selected = x.selected at hp
  change sum 1 (fun r => d.incidence 0 r * y.selected r) = (1 : Int) at row
  rw [hp] at row
  exact (by decide : sum 1 (fun r => d.incidence 0 r * x.selected r) ≠ (1 : Int)) row
end Probe
