"""Test whether changing a count in an inactive service is observable.

One train with a positive cargo request connects two distinct endpoints.
Its ordinary service option leaves the count for the alternative option
inactive. Check the complete candidate constraints with a nonzero count
and use the reference zero row to rule out every matching plan.
"""
from whole import solver_witness


def applicable(reference, compiled):
    return (compiled.get("observe") == "x" and ".mode" in compiled.get("feasible", "")
            and ".coaches" in compiled.get("feasible", "")
            and all(v in reference for v in ("def trainData ", "def stationData ", "def deadlineData ",
                                              "def inactiveCoordinates ", "x.coaches")))


def trial(reference, compiled, index=0):
    if not applicable(reference, compiled) or type(index) is not int or index < 0:
        raise ValueError("invalid service trial")
    return _TRIAL.replace("Trial0", f"Trial{index}").replace("@finite@", solver_witness._FINITE)


_TRIAL = """namespace Trial0
open WholeReference
private abbrev p0 : GParam := ⟨1,1,1,2⟩
private def d0 : GInput p0 := ⟨fun _ => 1,fun _ _ => true,fun i => if i = 0 then 0 else 2,
  fun _ _ => true,fun _ => 1,fun _ _ => 1,fun _ => 1,fun _ => 1,1,fun _ _ => 1,fun _ => 1,
  fun _ _ => true,1,fun _ => 1,1,fun _ => 1,fun _ => 1,1,fun _ => 1,fun _ _ => 1,fun _ => 0,
  fun _ => 1,fun _ _ => 1,fun _ => 1,1,fun _ _ => 1,fun _ => 3,1⟩
private def x0 : GPlan p0 := ⟨fun _ _ _ => 0,fun _ => 1,fun _ => 0,fun _ _ _ => 0,
   fun _ _ _ _ => 0,fun _ _ _ _ _ => 0,fun _ => 0,fun _ _ _ _ => 0⟩
def sampleInput : Option (Sigma GInput) := some ⟨p0,d0⟩
def admitted : Option (Σ p : GParam, {d : GInput p // (gold p).accepts d}) := by
  first
  | ortopia_try 320000 =>
    refine some ⟨p0,d0,?_⟩
    norm_num [gold,WholeReference.model,trainData,stationData,deadlineData,d0,p0,@finite@]
    all_goals decide
  | exact none
def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 1500000 =>
    apply Pilot.Finding.different
    intro h
    refine PlanGraph.candOnly (a := gold p0) (b := submitted p0)
      d0 x0 (admitted.get (by rfl)).2.property ?_ ?_ (h p0)
    · dsimp only [submitted,d0,p0,x0]
      norm_num [p0,@finite@]
    · rintro ⟨y,hy,hp,_⟩
      change y = x0 at hp
      subst y
      dsimp only [gold,WholeReference.model] at hy
      have inactive : inactiveCoordinates p0 d0 x0 := by
        repeat' first | exact hy | replace hy := hy.2
      have off := inactive.1 0
      norm_num [x0,d0] at off
  | exact .unknown
end Trial0
#print axioms Trial0.finding
#print axioms Trial0.admitted
#reduce Trial0.finding.status
#reduce Trial0.sampleInput.isSome
#reduce Trial0.admitted.isSome
"""
