"""Find a public Boolean coordinate that a reference mask always suppresses.

Probe a singleton index set with a true plan at another point. A feasible
submitted lift suffices only when the same observed plan is impossible for
every reference lift. No restriction on the objective is assumed.
"""
import re

from whole import solver_inputs, solver_witness


IMPORTS = solver_witness.IMPORTS


def _probe(reference, compiled):
    if compiled.get("observe") != "(Prod.fst x)":
        return None
    observe = reference.partition("observe :=")[2].partition("value :=")[0]
    if not all(token in observe for token in ("decide", "∈", "&&")):
        return None
    fields = solver_inputs._fields(reference, "Plan", "x")
    if not fields or any(f.result != "Bool" for f in fields):
        return None
    numeric = solver_inputs._NAT + solver_inputs._INT
    sets = [f for f in solver_inputs._fields(reference, "Input", "d")
            if not f.args and f.result.startswith("Finset ") and f.result[7:] in numeric]
    if len(sets) != 1 or sets[0].name not in observe:
        return None
    for field in fields:
        name = field.name[2:]
        if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name):
            continue
        if not re.search(r"&&\s+[\w.]+\." + name + r"\b", observe):
            continue
        if not any(a in numeric for a in field.args):
            continue
        if not all(a in numeric or a.startswith("Fin ") for a in field.args):
            continue
        pairs = solver_inputs.candidates(reference)
        if not pairs or pairs[0][1].count("∅") != 1:
            return None
        param, data = pairs[0]
        point = " ".join("1" if a in numeric else "⟨0, by decide⟩" for a in field.args)
        return param, data.replace("∅", "{0}"), name, point
    return None


def applicable(reference, compiled):
    return _probe(reference, compiled) is not None


def trial(reference, compiled, index=0):
    proposal = _probe(reference, compiled)
    if not proposal or type(index) is not int or index < 0:
        raise ValueError("invalid projection trial")
    param, data, field, point = proposal
    finite = solver_witness._FINITE
    return f"""namespace Trial{index}
def sampleInput : Option (Sigma GInput) := by
  first
  | ortopia_try 60000 =>
    exact some ⟨({param} : GParam), {data}⟩
  | exact none
def admitted : Option (Σ p : GParam, {{d : GInput p // (gold p).accepts d}}) := by
  first
  | ortopia_try 120000 =>
    let p : GParam := {param}
    let d : GInput p := {data}
    refine some ⟨p, d, ?_⟩
    dsimp only [p, d, gold, WholeReference.model]
    all_goals norm_num [{finite}]
  | exact none
def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 120000 =>
    apply Pilot.Finding.different
    intro h
    let z := admitted.get (by rfl)
    let p := z.1
    let d := z.2.val
    let x : (submitted p).Raw d := by
      refine ⟨?_, ?_⟩
      · constructor <;> intros <;> exact true
      · repeat' first | (intros; exact (1:ℝ)) | constructor
    refine PlanGraph.candOnly (a := gold p) (b := submitted p) d x z.2.property ?_ ?_ (h p)
    · dsimp only [x, d, p, z, admitted, sampleInput, Option.get, submitted]
      all_goals norm_num [{finite}]
    · rintro ⟨y, hy, hp, hv⟩
      have away := congrArg (fun q : GPlan p => q.{field} {point}) hp
      dsimp only [x, d, p, z, admitted, sampleInput, Option.get, gold, submitted, WholeReference.model] at away
      all_goals norm_num at away
  | exact .unknown
end Trial{index}
#print axioms Trial{index}.finding
#print axioms Trial{index}.admitted
#reduce Trial{index}.finding.status
#reduce Trial{index}.sampleInput.isSome
#reduce Trial{index}.admitted.isSome
"""
