import Reference
namespace Probe
open Contract Pilot
abbrev p : Parameter := ⟨integers, 1, 1, 1⟩
def d : Data p where
  contribution := fun _ _ => 1
  cost := fun _ => 1
  demand := fun _ _ => true
  prob := fun _ => 1
  epsilon := 0
def x : Decision p := ⟨fun _ => 1, fun _ => 1, fun _ => 1⟩
theorem valid : (Reference.model p).accepts d := by
  exact ⟨fun _ => (by decide : (0 : Int) ≤ 1), by decide, by decide, by decide,
    fun _ => ⟨(0 : Fin 1), rfl⟩⟩

def lift (covered met : Int) : Decision p :=
  ⟨x.chosen, fun _ => covered, fun _ => met⟩

private theorem oneCoordinate (f : Fin 1 → Int) (v : Int) (h : f 0 = v) :
    f = fun _ => v := by
  funext i
  have e : i = 0 := Fin.ext (by omega)
  simpa [e] using h

-- Enumerate every binary auxiliary assignment for the same observable plan.
-- A failure at just one attempted assignment is insufficient.
theorem lifts (y : Decision p) (plan : y.chosen = x.chosen)
    (c : binary (y.covered (0 : Fin 1))) (z : binary (y.met (0 : Fin 1))) :
    y = lift 0 0 ∨ y = lift 0 1 ∨ y = lift 1 0 ∨ y = lift 1 1 := by
  cases y with
  | mk chosen covered met =>
    change chosen = x.chosen at plan
    change (covered 0 = 0 ∨ covered 0 = 1) at c
    change (met 0 = 0 ∨ met 0 = 1) at z
    subst chosen
    rcases c with hc | hc <;> rcases z with hz | hz <;>
      rw [oneCoordinate covered _ hc, oneCoordinate met _ hz] <;> simp [lift]
end Probe
