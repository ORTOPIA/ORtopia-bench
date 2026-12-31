"""Check for a strict arrival constraint at a legal zero distance.

The piecewise speed integral collapses to the identity at unit speed.
The idle plan is legal. An auxiliary trajectory required to advance
strictly and preserve the integral cannot exist on a zero-length arc.
No upper or lower bounds on hidden arrival variables are guessed.
"""


def applicable(reference, compiled):
    rows = compiled.get("feasible", "")
    return (compiled.get("observe") == "(Prod.fst x)"
            and all(v in reference for v in ("inductive Site", "countAt", "distanceAt", "changeTime"))
            and all(v in rows for v in (".speed", ".changeTime", ".source", ".sink", ".distance", " > ")))


def trial(reference, compiled, index=0):
    if not applicable(reference, compiled) or type(index) is not int or index < 0:
        raise ValueError("invalid arrival trial")
    return _TRIAL.replace("Trial0", f"Trial{index}")


_TRIAL = """namespace Trial0
open WholeReference
private abbrev p0 : GParam := ⟨1,1⟩
private def d0 : GInput p0 :=
  ⟨fun _ _ => 0, fun _ => 0, fun _ => 1, fun _ => 0, fun _ => 1, fun _ => 1,
    1,1,0,fun i => (i.val : ℝ) + 1, fun _ => 1⟩
private def a0 : GPlan p0 := fun _ => none
def sampleInput : Option (Sigma GInput) := some ⟨p0,d0⟩
def admitted : Option (Σ p : GParam, {d : GInput p // (gold p).accepts d}) := by
  first
  | ortopia_try 200000 =>
    refine some ⟨p0,d0,?_⟩
    dsimp only [gold,WholeReference.model,d0]
    refine ⟨fun _ _ => le_rfl, fun _ => ⟨le_rfl, zero_le_one⟩, fun _ => zero_le_one,
        zero_le_one,zero_le_one,fun _ => zero_lt_one,?_,?_⟩
    · norm_num
    · intro i j h
      exact add_lt_add_right (Nat.cast_lt.mpr (show i.val < j.val from h)) (1:ℝ)
  | exact none
def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 1200000 =>
    apply Pilot.Finding.different
    intro h
    refine PlanGraph.refOnly (a := gold p0) (b := submitted p0)
      d0 a0 (admitted.get (by rfl)).2.property ?_ ?_ (h p0)
    · simp [gold,WholeReference.model,a0,countAt]
    · rintro ⟨y,hy,_,_⟩
      have step := hy.1 .source .sink ⟨by decide,by decide,by decide⟩ 0 le_rfl
      norm_num [d0] at step
      exact (ne_of_gt step.1) step.2
  | exact .unknown
end Trial0
#print axioms Trial0.finding
#print axioms Trial0.admitted
#reduce Trial0.finding.status
#reduce Trial0.sampleInput.isSome
#reduce Trial0.admitted.isSome
"""
