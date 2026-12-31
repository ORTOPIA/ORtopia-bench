"""Test whether a fast unit can carry a visible parent selection.

One unit delivers both energy and reserve. A feasible primal plan with
zero prices and zero dual multipliers still needs a matching reference
lift. A mismatch of the public parent bit excludes every possible lift.
"""
from whole import solver_witness


def applicable(reference, compiled):
    return (compiled.get("observe") == "x"
            and all(t in reference for t in ("structure Decision", "def genOk ", "x.parent g = false",
                                             "def pricingSupport ", "x.toPlan", "d.slow", "x.offered"))
            and all(t in compiled.get("feasible", "") for t in
                    (".parent", ".slow", ".offered", ".reserveOffer", "∃")))


def profile(reference, compiled):
    return "fast-parent" if applicable(reference, compiled) else None


def trial(reference, compiled, index=0):
    if not applicable(reference, compiled) or type(index) is not int or index < 0:
        raise ValueError("invalid market trial")
    return _TRIAL.replace("Trial0", f"Trial{index}").replace("@finite@", solver_witness._FINITE)


_TRIAL = """namespace Trial0
open WholeReference
private abbrev p0 : GParam := ⟨1,1,1,1,1,1,1⟩
private def d0 : GInput p0 := ⟨fun _ => false,fun _ => 0,fun _ => 0,fun _ => 0,
  fun _ => 0,fun _ => 0,fun _ => 1,fun _ => 0,fun _ => 1,fun _ => 2,fun _ => 1,
  fun _ => 0,fun _ => 1,fun _ => 0,fun _ => 1,fun _ => 0,fun _ => 1,fun _ _ => 1,fun _ => 1⟩
private def x0 : GPlan p0 := ⟨fun _ => true,fun _ => 1,fun _ => 1,fun _ => 0,fun _ => 0,
  fun _ => 0,fun _ => 0,fun _ => 0⟩
def sampleInput : Option (Sigma GInput) := some ⟨p0,d0⟩
def admitted : Option (Σ p : GParam, {d : GInput p // (gold p).accepts d}) := by
  first
  | ortopia_try 320000 =>
    refine some ⟨p0,d0,?_⟩
    exact trivial
  | exact none
def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 1500000 =>
    apply Pilot.Finding.different
    intro h
    refine PlanGraph.candOnly (a := gold p0) (b := submitted p0)
      d0 x0 (admitted.get (by rfl)).2.property ?_ ?_ (h p0)
    · dsimp only [submitted,d0,p0,x0]
      norm_num [p0,Gen,Bid,Area,Consumer,Zone,Facet,@finite@]
      all_goals repeat' first | apply Exists.intro 0 | apply And.intro
      all_goals norm_num
    · rintro ⟨y,hy,hp,_⟩
      change Decision.toPlan y = x0 at hp
      have row : genOk d0 y 0 := hy.1 0
      simp [genOk,d0,hp,x0] at row
  | exact .unknown
end Trial0
#print axioms Trial0.finding
#print axioms Trial0.admitted
#reduce Trial0.finding.status
#reduce Trial0.sampleInput.isSome
#reduce Trial0.admitted.isSome

"""
