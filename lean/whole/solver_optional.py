"""Probe nested plans with masked diagonal entries on a depot-only graph."""
import re

from whole import solver_inputs, solver_transfer, solver_witness


IMPORTS = solver_witness.IMPORTS


def applicable(reference, compiled):
    rows = compiled.get("feasible", "")
    params = solver_inputs._fields(reference, "Parameter", "p")
    return (compiled.get("observe") == "(Prod.fst x)" and "Option" in rows and "≠" in rows
            and "Option (Fin" in reference and bool(params)
            and all(not f.args and f.result in solver_inputs._NAT for f in params)
            and bool(re.search(r"\.\w+\s+(\w+)\s+\1\s*=\s*false", reference)))


def trial(reference, compiled, index=0):
    if not applicable(reference, compiled) or type(index) is not int or index < 0:
        raise ValueError("invalid optional index trial")
    defs = ", ".join(("gold", "submitted", "WholeReference.model",
                      *solver_transfer.helpers(reference), solver_witness._FINITE))
    return _TRIAL.replace("@defs@", defs).replace("@index@", str(index))


_TRIAL = """namespace Trial@index@
private theorem optionalAll (P : Option (Fin 0) → Prop) :
    (∀ i, P i) ↔ P none := by
  refine ⟨fun h => h none, ?_⟩
  rintro h (_|i)
  · exact h
  · exact Fin.elim0 i
private theorem depot : (default : Option (Fin 0)) = none := rfl

def sampleInput : Option (Sigma GInput) := by
  first
  | ortopia_try 95000 =>
    let p : GParam := by constructor <;> exact 0
    let d : GInput p := by
      constructor <;> first | exact fun i => Fin.elim0 i | exact (0:ℝ) | exact fun _ _ => (0:ℝ)
    exact some ⟨p,d⟩
  | exact none

def admitted : Option (Σ p : GParam, {d : GInput p // (gold p).accepts d}) := by
  first
  | ortopia_try 180000 =>
    let z := sampleInput.get (by rfl)
    refine some ⟨z.1, z.2, ?_⟩
    dsimp only [gold, WholeReference.model, z, sampleInput, Option.get]
    all_goals norm_num [@defs@, optionalAll]
  | exact none

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 500000 =>
    apply Pilot.Finding.different
    intro h
    let z := admitted.get (by rfl)
    let p := z.1
    let d := z.2.val
    let x : (submitted p).Raw d := by
      refine ⟨?_, fun i => Fin.elim0 i⟩
      constructor
      all_goals
        first
        | exact fun i => Fin.elim0 i
        | constructor <;> first
          | exact fun i => Fin.elim0 i
          | exact fun _ _ => true
          | exact fun _ _ => (0 : ℝ)
    refine PlanGraph.candOnly (a := gold p) (b := submitted p) d x z.2.property ?_ ?_ (h p)
    · dsimp only [x, d, p, z, admitted, sampleInput, Option.get, submitted]
      all_goals norm_num [@defs@, optionalAll, depot]
    · rintro ⟨y, hy, hp, hv⟩
      dsimp only [gold, WholeReference.model, submitted] at hp
      subst y
      dsimp only [x, d, p, z, admitted, sampleInput, Option.get, gold, WholeReference.model] at hy
      all_goals norm_num [@defs@, optionalAll, depot] at hy
  | exact .unknown
end Trial@index@
#print axioms Trial@index@.finding
#print axioms Trial@index@.admitted
#reduce Trial@index@.finding.status
#reduce Trial@index@.sampleInput.isSome
#reduce Trial@index@.admitted.isSome
"""
