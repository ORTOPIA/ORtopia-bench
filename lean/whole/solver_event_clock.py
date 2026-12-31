"""Compare a reported departure with the timestamp on the active leg.

Take one delivery made by air and a truck going directly between two
distinct depots. The last stop carries no flight. Vary only its private
departure clock and check whether the projection reports the later time
for the flight that actually launched at the origin.
"""
from whole import solver_witness


def applicable(reference, compiled):
    rows = compiled.get("feasible", "")
    return (compiled.get("observe") == "(Prod.fst x)"
            and all(t in compiled.get("raw_type", "") for t in ("GPlan p", ".Pos p", ".Customer p", "×"))
            and all(t in reference for t in ("def intervalOk ", "def jobs ", "def orderAt ",
                                             "d.depot ≠ d.terminal", "x.droneDeparture", "x.fly"))
            and all(t in rows for t in (".droneDeparture", ".fly", ".truckDeparture",
                                        "Prod.fst (Prod.snd x)", "Fin.last")))


def profile(reference, compiled):
    return "event-clock" if applicable(reference, compiled) else None


def trial(reference, compiled, index=0):
    if type(index) is not int or index < 0 or not applicable(reference, compiled):
        raise ValueError("invalid event-clock probe")
    return _TRIAL.replace("Trial0", f"Trial{index}").replace("@finite@", solver_witness._FINITE)


_TRIAL = """namespace Trial0
open WholeReference
private abbrev p0 : GParam := ⟨1,0,1,0⟩
private def d0 : GInput p0 := ⟨fun _ => 2,0,1,fun _ => false,fun _ _ => 0,
  fun _ _ _ _ => 0,fun _ _ _ _ => 1,fun _ => 0,fun _ => 0,
  fun _ => 0,fun _ => 0,2⟩
private def x0 : GPlan p0 := ⟨fun s => if s.val = 0 then 0 else 1,
  fun _ _ s => decide (s.val = 0),fun _ _ _ => false,fun _ => 0,fun _ => 0,
  fun _ => 0,fun _ => 1,fun _ => 0,fun _ => 0,0⟩
private def dep : Pos p0 → Customer p0 → ℝ := fun s _ => if s.val = 0 then 0 else 1
private def arr : Interval p0 → Customer p0 → ℝ := fun _ _ => 0
def sampleInput : Option (Sigma GInput) := some ⟨p0,d0⟩
def admitted : Option (Σ p : GParam, {d : GInput p // (gold p).accepts d}) := by
  first
  | ortopia_try 320000 =>
    refine some ⟨p0,d0,?_⟩
    exact ⟨by decide,fun _ _ _ => Subsingleton.elim _ _,fun i => by change ((2:Fin 3) ≠ 0 ∧ (2:Fin 3) ≠ 1); decide⟩
  | exact none
def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 1500000 =>
    apply Pilot.Finding.different
    intro h
    refine PlanGraph.candOnly (a := gold p0) (b := submitted p0)
      d0 (x0,dep,arr) (admitted.get (by rfl)).2.property ?_ ?_ (h p0)
    · dsimp only [submitted,d0,p0,x0,dep,arr]
      simp only [p0,Pos,Customer,Node,Interval,Drone,Nat.reduceAdd,@finite@]
      norm_num [Fin.ext_iff]
    · rintro ⟨y,hy,hp,_⟩
      change y = x0 at hp
      subst y
      dsimp only [gold,WholeReference.model,feasible] at hy
      obtain ⟨_,_,_,_,_,_,_,_,_,_,t,_⟩ := hy
      have bad := ((t 0).2.2.2.2.2.2.2 0).1
      norm_num [x0,d0,jobs,bit,Drone,p0,@finite@] at bad
  | exact .unknown
end Trial0
#print axioms Trial0.finding
#print axioms Trial0.admitted
#reduce Trial0.finding.status
#reduce Trial0.sampleInput.isSome
#reduce Trial0.admitted.isSome
"""
