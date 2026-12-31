"""Test a forced first-stage action under a one-point probability law.

Two resource inequalities make the local decision set a compact
singleton. Check support, recourse and integrability before transferring
the policy. An empty future does not imply a zero initial action.
"""
from whole import solver_witness
from whole.open_helpers import TACTIC


def applicable(reference, compiled):
    rows = compiled.get("feasible", "")
    return (compiled.get("observe") == "x"
            and all(token in rows for token in ("Fin.val", ".support", ".action", "Measurable"))
            and all(token in reference for token in
                    ("abbrev Path", "private def feasiblePolicy", "IsCompact",
                     "private def localSet", "resourceMatrix", "previousMatrix")))


def trial(reference, compiled, index=0):
    if not applicable(reference, compiled) or type(index) is not int or index < 0:
        raise ValueError("invalid initial policy trial")
    # Generic trials with private admissibility data already include the
    # private-definition tactic in their first namespace's preamble.
    preamble = "" if index and solver_witness._private_domain(reference) else TACTIC
    return preamble + _TRIAL.replace("Trial0", f"Trial{index}")


_TRIAL = """namespace Trial0
open WholeReference MeasureTheory
open scoped BigOperators
private abbrev p0 : GParam := ⟨0,fun _ => 1,fun _ => 1,fun _ => 0,fun _ => 0,fun _ => 2⟩
private def w0 : Path p0 := fun _ _ => 1
private def sign0 (i : Fin 2) : ℝ := if i.val = 0 then 1 else -1
private def d0 : GInput p0 := ⟨Measure.dirac w0,{w0},fun _ _ _ => 0,fun _ _ _ => 0,
  fun _ _ => sign0,fun _ _ _ _ => 0,fun _ _ _ _ _ => 0,fun _ _ r _ => sign0 r⟩
private def a0 : GPlan p0 := ⟨fun _ _ _ => 1⟩

private theorem point : {v : Fin 1 → ℝ | (∀ i : Fin 1, i.val < 0 → ∃ z : Int, v i = (z:ℝ)) ∧
    ∀ j : Fin 2, sign0 j ≤ ∑ i, sign0 j * v i} = {fun _ => 1} := by
  ext v
  simp only [Set.mem_setOf_eq,Set.mem_singleton_iff]
  constructor
  · intro h
    have lo := h.2 0
    have hi := h.2 1
    norm_num [sign0,Fin.sum_univ_succ] at lo hi
    funext i
    rw [Subsingleton.elim i 0]
    exact le_antisymm hi lo
  · rintro rfl
    simp [Fin.sum_univ_succ]

def sampleInput : Option (Sigma GInput) := some ⟨p0,d0⟩
def admitted : Option (Σ p : GParam, {d : GInput p // (gold p).accepts d}) := by
  first
  | ortopia_try 1500000 =>
    refine some ⟨p0,d0,?_⟩
    dsimp only [gold,WholeReference.model]
    have q := True.intro
    ortopia_open q [measurableData,localSet,stage,total]
    refine ⟨?_,rfl,fun _ => Nat.zero_le _,?_,?_,?_,?_,?_,?_⟩
    · exact Measure.dirac.isProbabilityMeasure
    · intro t
      exact ⟨fun _ => measurable_const,fun _ => ⟨measurable_const,fun _ => measurable_const⟩,
        fun _ _ _ _ => measurable_const,fun _ => ⟨measurable_const,fun _ => measurable_const⟩⟩
    · intro w
      change w = w0 ↔ _
      constructor
      · rintro rfl U hu hw
        simp [d0,Measure.dirac_apply' _ hu.measurableSet,hw]
      · intro h
        by_contra ne
        have hz := h {w0}ᶜ isClosed_singleton.isOpen_compl ne
        exact hz (by simp [d0])
    · rintro w hw
      change w = w0 at hw
      subst w
      exact fun _ => rfl
    · intro t
      dsimp only [d0,p0,D]
      rw [point]
      exact ⟨Filter.eventually_of_forall (fun _ => isCompact_singleton),integrable_const _⟩
    · intro w _ t y _
      refine ⟨fun _ => 1,?_,fun i => Fin.elim0 i⟩
      simp [d0,p0,D,Fin.sum_univ_succ]
    · intro x hx
      simp [d0]
  | exact none
def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 1500000 =>
    apply Pilot.Finding.different
    intro h
    refine PlanGraph.refOnly (a := gold p0) (b := submitted p0)
      d0 a0 (admitted.get (by rfl)).2.property ?_ ?_ (h p0)
    · dsimp only [gold, WholeReference.model]
      ortopia_open h [feasiblePolicy,policy,stage,localSet]
      refine ⟨fun _ => ⟨fun _ => rfl,fun _ => measurable_const⟩,
          Filter.eventually_of_forall fun w t => ⟨?_,fun i => Fin.elim0 i⟩⟩
      simp [d0,p0,D,a0,Fin.sum_univ_succ]
    · rintro ⟨y,hy,hp,hv⟩
      change y = a0 at hp
      subst y
      exact one_ne_zero (hy.1 0 rfl w0 (Set.mem_singleton _) 0)
  | exact .unknown
end Trial0
#print axioms Trial0.finding
#print axioms Trial0.admitted
#reduce Trial0.finding.status
#reduce Trial0.sampleInput.isSome
#reduce Trial0.admitted.isSome
"""
