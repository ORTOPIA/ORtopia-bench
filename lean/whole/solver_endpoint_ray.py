"""Test the difference between an endpoint ray and a bounded segment.

An offline unit has zero output. A constant cost line over [1, 2] can
represent it on the extension of the first piece, but not if the lift
both selects a segment and enforces that segment's lower endpoint.
"""
from whole import solver_witness


def applicable(reference, compiled):
    rows = compiled.get("feasible", "")
    return (compiled.get("observe") == "(Prod.fst x)" and ".breakMW" in rows
            and all(v in reference for v in ("private def costGraph ", "private def past ",
                                              "private def recent ", "breakCost", "productionCost")))


def trial(reference, compiled, index=0):
    if not applicable(reference, compiled) or type(index) is not int or index < 0:
        raise ValueError("invalid endpoint ray trial")
    return _TRIAL.replace("Trial0", f"Trial{index}").replace("@finite@", solver_witness._FINITE)


_TRIAL = """namespace Trial0
open WholeReference
open private bit recent costGraph past from WholeReference
private abbrev p0 : GParam := ⟨1,fun _ => 1⟩
private def d0 : GInput p0 := ⟨false,0,1,1,1,2,2,2,2,1,0,0,fun _ => 0,fun _ => 0,
  fun _ k => (k.val : ℝ) + 1, fun _ _ => 0⟩
private def a0 : Raw p0 := ⟨⟨fun _ => false,fun _ => false,fun _ => 0⟩,fun _ => 0⟩
def sampleInput : Option (Sigma GInput) := some ⟨p0,d0⟩
def admitted : Option (Σ p : GParam, {d : GInput p // (gold p).accepts d}) := by
  first
  | ortopia_try 200000 =>
    refine some ⟨p0,d0,?_⟩
    norm_num [gold, WholeReference.model,d0,p0,T,@finite@]
  | exact none
def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 1200000 =>
    apply Pilot.Finding.different
    intro h
    refine PlanGraph.refOnly (a := gold p0) (b := submitted p0)
      d0 a0 (admitted.get (by rfl)).2.property ?_ ?_ (h p0)
    · dsimp only [gold,WholeReference.model]
      constructor
      · norm_num [d0,a0]
      · intro i
        rw [Subsingleton.elim i 0]
        norm_num [a0,d0,T,p0,bit,past,recent,costGraph,@finite@]
        all_goals refine ⟨-1,?_⟩
        all_goals norm_num
    · rintro ⟨y,hy,hp,_⟩
      rcases y with ⟨z,m⟩
      change z = a0.toDecision at hp
      subst z
      obtain ⟨_,_,_,_,_,_,_,_,pick,box,out,_⟩ := hy
      specialize pick 0
      specialize box 0 0
      specialize out 0
      norm_num [a0,d0,p0,T,@finite@] at pick box out
      cases e : (m 0).1 0 <;> norm_num [Finset.filter_singleton,e,← out] at box pick
  | exact .unknown
end Trial0
#print axioms Trial0.finding
#print axioms Trial0.admitted
#reduce Trial0.finding.status
#reduce Trial0.sampleInput.isSome
#reduce Trial0.admitted.isSome
"""
