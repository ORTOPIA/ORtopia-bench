"""Test the capacity of a link under simultaneous disruptions.

Choose two distinct sites, one link, one commodity and two event levels.
Zero support endpoints and a vanishing dual lower bound force the link
multipliers to zero. A primal recourse formulation with overlapping hits
can instead demand a nonnegative volume bounded above by minus one.
"""


def applicable(reference, compiled):
    rows = compiled.get("feasible", "")
    return (compiled.get("observe") == "x" and "CompleteReliefEpigraph.model" in reference
            and all(t in rows for t in ("∃", ".nominal", ".source", ".target", ".available", ".volume", "∑")))


def profile(reference, compiled):
    return "overlap-capacity" if applicable(reference, compiled) else None


def trial(reference, compiled, index=0):
    if type(index) is not int or index < 0 or not applicable(reference, compiled):
        raise ValueError("invalid overlap-capacity probe")
    return _TRIAL.replace("Trial0", f"Trial{index}")


_TRIAL = """namespace Trial0
open CompleteReliefEpigraph
private abbrev p0 : GParam := ⟨2,1,2,1⟩
private def zeroRange : Support := ⟨0,0,0⟩
private def d0 : GInput p0 := ⟨fun _ => 0,fun _ => 1,fun _ => 0,fun _ => 1,
  fun _ => 1,fun _ => 1,fun _ => 0,fun _ => 1,fun _ => 0,fun _ => 0,
  fun _ _ => 0,fun _ => 1,fun _ => 0,fun _ => 0,fun _ _ _ => zeroRange,
  fun _ _ _ => zeroRange,fun _ _ => zeroRange,fun _ _ => 0,fun _ _ => zeroRange⟩
private def x0 : GPlan p0 := ⟨fun _ => false,fun _ _ => 0,fun _ _ _ => 0,
   fun _ _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,0⟩

private theorem valid : (gold p0).feasible d0 x0 := by
  refine ⟨fun _ _ => le_rfl,?_,?_⟩
  · intro i
    simp [d0,x0,bit]
  · intro v hv
    have orig (e : E p0) : v.origin e = 0 :=
      le_antisymm (hv.2.2 e).1 (((hv.2.2 e).2.2 (by decide)).1)
    have dest (e : E p0) : v.destination e = 0 :=
      le_antisymm (hv.2.2 e).2.1 (((hv.2.2 e).2.2 (by decide)).2)
    simp [inner,d0,x0,endpoint,zeroRange,orig,dest]
def sampleInput : Option (Sigma GInput) := some ⟨p0,d0⟩
def admitted : Option (Σ p : GParam, {d : GInput p // (gold p).accepts d}) := by
  first
  | ortopia_try 425000 =>
    refine some ⟨p0,d0,?_⟩
    dsimp only [gold,WholeReference.model,CompleteReliefEpigraph.model]
    norm_num [supportOK,d0,supported,zeroRange,roadLower,p0,List.finRange]
  | exact none
def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 850000 =>
    apply Pilot.Finding.different
    intro h
    refine PlanGraph.refOnly (a := gold p0) (b := submitted p0)
      d0 x0 (admitted.get (by rfl)).2.property valid ?_ (h p0)
    rintro ⟨y,hy,_,_⟩
    dsimp only [submitted] at hy
    have scenario := hy.2.2 (fun _ _ => 1) (fun _ _ _ => 0) (fun _ _ => 0)
      (fun _ _ _ => 0) (fun _ _ => 0)
    obtain ⟨buy,store,miss,f,hf⟩ := scenario (by norm_num [d0,zeroRange])
    have pos := hf.2.1 0 0
    have cap := hf.2.2.1 0 0 (Or.inl rfl)
    norm_num [d0,p0,Fin.sum_univ_succ] at cap
    refine (not_lt_of_ge pos) (lt_of_le_of_lt cap ?_)
    norm_num
  | exact .unknown
end Trial0
#print axioms Trial0.finding
#print axioms Trial0.admitted
#reduce Trial0.finding.status
#reduce Trial0.sampleInput.isSome
#reduce Trial0.admitted.isSome
"""
