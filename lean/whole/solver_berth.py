"""Probe unguarded diagonals in public spatio-temporal order matrices.

Run one task in one period with unit work, a worker, a crane and a truck.
Switch one diagonal coordinate at a time. Detection only chooses which
candidate to try. The whole plan and the missing reference lift are
checked by Lean under the original admission predicate.
"""
import re

from whole import solver_witness


def _column(reference, compiled):
    if (compiled.get("observe") != "x" or
            not all(t in reference for t in ("def berthOk ", "def resources ", "def cargo ",
                        "x.berthStart", "d.workload", "d.craneAvailable", "x.operating"))):
        return None
    rows = compiled.get("feasible", "")
    for key in ("before", "left"):
        if (re.search(r"x\." + key + r"\s+(\w+)\s+\1\s*=\s*false", reference)
                and "." + key in rows and not re.search(
                    r"\." + key + r"\s+x\)\s+(\w+)\s+\1\b", rows)):
            return key
    return None


def applicable(reference, compiled):
    return _column(reference, compiled) is not None


def profile(reference, compiled):
    key = _column(reference, compiled)
    return "berth-" + key if key else None


def trial(reference, compiled, index=0):
    key = _column(reference, compiled)
    if not key or type(index) is not int or index < 0:
        raise ValueError("invalid diagonal proposal")
    return (_TRIAL.replace("Trial0", f"Trial{index}").replace("@finite@", solver_witness._FINITE)
            .replace("@before@", "true" if key == "before" else "false")
            .replace("@left@", "true" if key == "left" else "false"))


_TRIAL = """namespace Trial0
open WholeReference
private abbrev p0 : GParam := ⟨1,2,1,1,1⟩
private def d0 : GInput p0 := ⟨fun _ => 1,fun _ => 0,fun _ _ => 1,
  fun _ _ => true,fun _ _ => true,fun _ => 1,1,fun _ => 1,1,2⟩
private def x0 : GPlan p0 := ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ _ => @before@,
  fun _ _ => @left@,fun _ _ => 0,fun _ s _ => decide (s.val = 0),
  fun _ _ _ => true,fun _ _ => 1,fun _ _ => 1⟩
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
      norm_num [p0,Ship,Crane,Period,Worker,Pos,@finite@]
      all_goals decide
    · rintro ⟨y,hy,hp,_⟩
      change y = x0 at hp
      subst y
      dsimp only [gold,WholeReference.model] at hy
      have row := hy.1.1 0
      simp [x0] at row
  | exact .unknown
end Trial0
#print axioms Trial0.finding
#print axioms Trial0.admitted
#reduce Trial0.finding.status
#reduce Trial0.sampleInput.isSome
#reduce Trial0.admitted.isSome

"""
