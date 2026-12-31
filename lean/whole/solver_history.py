"""Test which parts of a process history are visible to a constraint.

A single step separates sampling at the start and end of an interval.
Two paths with identical stocks but different demand histories separate
actions constrained by current state from actions constrained by history.
Each witness proves the entire submitted plan feasible. In the second
probe every period has zero cost and the mean is zero on either path.
"""
from whole import solver_witness


def profile(reference, compiled):
    if compiled.get("observe") != "x":
        return None
    rows = compiled.get("feasible", "")
    if (all(s in reference for s in ("private def tick", "private def bit", "private def change",
                                     "d.departCap", "d.arriveCap", "d.transit", "d.connection"))
            and all(s in rows for s in (".departCap", "Fin.val", ".low", ".high"))):
        return "step-sample"
    if (all(s in reference for s in ("d.hasAverageLimit", "d.averageLimit", "x.trucks",
                                     "x.depot", "x.stock", "d.expect", "d.production", "d.demand"))
            and all(s in rows for s in (".production", ".demand", ".trucks", ".stock"))):
        return "history-merge"
    return None


def applicable(reference, compiled):
    return profile(reference, compiled) is not None


def trial(reference, compiled, index=0):
    tag = profile(reference, compiled)
    if tag is None or type(index) is not int or index < 0:
        raise ValueError("invalid history probe")
    body = _TRIAL.replace("Trial0", f"Trial{index}")
    for n, segment in enumerate(_PROFILES[tag]):
        body = body.replace(f"@{n}@", segment)
    return body.replace("@finite@", solver_witness._FINITE)


_PROFILES = {
    "step-sample": (
        """open WholeReference
open private bit change tick from WholeReference
private abbrev p0 : GParam := ⟨1,2,0,1,fun _ => 0⟩
private def d0 : GInput p0 := ⟨fun _ => 0,fun _ => 1,fun _ i => Fin.elim0 i,
  fun _ _ => false, fun _ _ => 1,fun _ _ => 1,fun _ _ => 1,fun _ => 1,fun _ => 1,
  fun _ => 1,fun _ => 1,fun _ => 1,fun _ _ => 0,fun _ _ => 1,fun _ _ => 1⟩
private def x0 : GPlan p0 := fun _ _ t => decide (1 ≤ t)""",
        """    all_goals decide""",
        """      all_goals intros
      all_goals first | omega | decide""",
        """      have row := hy.2.1 0 0
      norm_num [x0,d0,p0,change,tick,bit,@finite@] at row"""),
    "history-merge": (
        """open WholeReference
private abbrev p0 : GParam := ⟨Bool,1⟩
private def d0 : GInput p0 := ⟨1,0,1,0,0,0,0,0,0,1,fun _ => 1,fun _ => 0,
  fun _ => 1,fun _ _ => 0,fun w _ _ => if w then 1 else 0,
  fun f => (f true + f false)/2,fun _ => 0,fun f => ∀ n, f n = 0⟩
private def x0 : GPlan p0 := ⟨fun _ _ => 0,fun _ _ => 0,fun _ _ _ => 0,fun _ _ _ => 0,
  fun w n _ => if n = 0 then 0 else if w then 1 else 0⟩""",
        """    all_goals intros
    all_goals split <;> norm_num""",
        """      all_goals repeat' apply And.intro
      all_goals intro n
      all_goals first
        | (intro same; have zero := Nat.eq_zero_of_le_zero (same 0); simp [zero])
        | (split <;> norm_num)""",
        """      have row := hy.2.2.2.2.1 true false 1 ⟨rfl,rfl⟩
      have bad := congrFun row.2.2 0
      cases bad"""),
}


_TRIAL = """namespace Trial0
@0@
def sampleInput : Option (Sigma GInput) := some ⟨p0,d0⟩
def admitted : Option (Σ p : GParam, {d : GInput p // (gold p).accepts d}) := by
  first
  | ortopia_try 320000 =>
    refine some ⟨p0,d0,?_⟩
    norm_num [gold,WholeReference.model,d0,p0,@finite@]
@1@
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
@2@
    · rintro ⟨y,hy,hp,_⟩
      change y = x0 at hp
      subst y
      dsimp only [gold,WholeReference.model] at hy
@3@
  | exact .unknown
end Trial0
#print axioms Trial0.finding
#print axioms Trial0.admitted
#reduce Trial0.finding.status
#reduce Trial0.sampleInput.isSome
#reduce Trial0.admitted.isSome

"""
