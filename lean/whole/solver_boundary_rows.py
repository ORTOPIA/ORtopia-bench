"""Probe masked Boolean decisions and the signs of derived quantities.

Inactive coefficients can leave decisions observable. A signed input can
also violate a nonnegativity row omitted in a linearization. Both proposals
need certified admissible inputs and whole-graph refutations.
"""
import re

from whole import solver_inputs, solver_transfer, solver_witness


IMPORTS = solver_witness.IMPORTS
_GUARD = re.compile(r"WholeReference\.Input\.(\w+) d(?: v\d+)* = false → [^∧]*? = false\b")
_PLAN = """refine ⟨?_, ?_⟩
      · constructor <;> intros <;> first | exact true | exact (0:ℝ) | exact ⟨0, by decide⟩
      · intro i
        constructor <;> intros <;> first | exact false | exact (0:ℝ)"""


def _constant(field, value):
    if field.args:
        return "(fun " + "_ " * len(field.args) + "=> " + value + ")"
    return value


def _probe(reference, compiled):
    if compiled.get("observe") != "x" or solver_witness._private_domain(reference):
        return None
    rows = " ".join(re.sub(r"[()]", " ", compiled.get("feasible", "")).split())
    guards = set(_GUARD.findall(rows))
    if not guards:
        return None
    plan = solver_inputs._fields(reference, "Plan", "x")
    if len(plan) != 2 or plan[0].args or len(plan[1].args) != 1:
        return None

    params = solver_inputs._fields(reference, "Parameter", "p")
    if not params or any(f.result not in solver_inputs._NAT for f in params):
        return None
    # Scalar sizes are one. Empty subordinate index sets avoid introducing
    # unnecessary response variables. All constructors are checked by Lean.
    sizes = [_constant(f, "0" if f.args else "1") for f in params]
    aliases = {name: (arg, body) for name, arg, body in re.findall(
        r"(?m)^abbrev (\w+)(?:\s+\((\w+) : (?:Parameter|Nat)\))?\s*:=\s*(.+)$", reference)}
    inputs = [solver_inputs._resolve(f, aliases)
              for f in solver_inputs._fields(reference, "Input", "d")]
    if not any(f.result == "Bool" and f.name[2:] in guards
               and re.search(r"\bif\s+" + re.escape(f.name) + r"\b", reference) for f in inputs):
        return None
    positive = set(re.findall(r"\b0\s*<\s*(d\.\w+)", solver_inputs._admission(reference)))
    data = []
    for f in inputs:
        if f.result == "Bool":
            value = "false"
        elif f.result.startswith("Fin "):
            value = "⟨0, by decide⟩"
        elif f.result in solver_inputs._REAL + solver_inputs._NAT + solver_inputs._INT:
            value = "1" if f.name in positive else "0"
        else:
            return None
        data.append(_constant(f, value))
    return "⟨" + ", ".join(sizes) + "⟩", "⟨" + ", ".join(data) + "⟩"


def _signed_probe(reference, compiled):
    """Find a derived nonnegative quantity whose coefficient can be negative."""
    if compiled.get("observe") != "x" or "∑" not in compiled.get("feasible", ""):
        return None
    # Analyze a two-block horizon and a selected mode. The initial unit
    # demand is split evenly between the two blocks.
    horizon = re.search(r"Fin\s*\(2\s*\*\s*\(p\.(\w+)\s*\+\s*1\)\)", reference)
    if not horizon:
        return None
    for lo, fn, mode in re.findall(
            r"(d\.\w+)\s+\(x\.\w+ [^)]*\)\s*≤\s*(\w+) d x \w+ \w+ (\w+)", reference):
        if not re.search(r"0 ≤ " + fn + r" d x \w+ \w+ " + mode + r"\b", reference):
            continue
        tag = re.search(r"abbrev " + mode + r"\s*:\s*(\w+)\s*:=\s*([1-9])\b", reference)
        scale = re.search(r"def " + fn + r"\b[^\n]*:=\s*(d\.\w+) \w+ \* (d\.\w+) \w+ \* (x\.\w+)", reference)
        if tag and scale:
            break
    else:
        return None
    params = solver_inputs._fields(reference, "Parameter", "p")
    inputs = solver_inputs._fields(reference, "Input", "d")
    plan = solver_inputs._fields(reference, "Plan", "x")
    if not params or not plan or any(f.args or f.result not in solver_inputs._NAT for f in params):
        return None
    sizes = ["0" if f.name[2:] == horizon[1] else "1" for f in params]
    active = set(re.findall(r"\)\s*≤\s*(d\.\w+)", reference))
    active.add(scale[2])
    data = []
    for f in inputs:
        if f.result not in solver_inputs._REAL + solver_inputs._NAT:
            return None
        value = "(-1)" if f.name in (scale[1], lo) else "1" if f.name in active else "0"
        data.append(_constant(f, value))
    choices = []
    for f in plan:
        if f.args[-1:] == (tag[1],) and (f.name == scale[3] or f.result == "Bool"):
            test = f"m.val = {tag[2]}"
            body = "decide (" + test + ")" if f.result == "Bool" else "if " + test + " then 1/2 else 0"
            choices.append("(fun " + "_ " * (len(f.args)-1) + "m => " + body + ")")
        else:
            value = (tag[2] if f.result == tag[1] else "false" if f.result == "Bool"
                     else "⟨0, by decide⟩" if f.result.startswith("Fin ") else "0")
            choices.append(_constant(f, value))
    return tuple("⟨" + ", ".join(row) + "⟩" for row in (sizes, data, choices))


def applicable(reference, compiled):
    return profile(reference, compiled) is not None


def profile(reference, compiled):
    if _probe(reference, compiled):
        return "masked-switch"
    if _signed_probe(reference, compiled):
        return "negative-density"
    return None


def trial(reference, compiled, index=0):
    if type(index) is not int or index < 0:
        raise ValueError("invalid trial index")
    pair = _probe(reference, compiled)
    if pair:
        return solver_witness.trial(reference, pair, index, plan=_PLAN)
    signed = _signed_probe(reference, compiled)
    if not signed:
        raise ValueError("unsupported boundary trial")
    param, data, decision = signed
    defs = ", ".join(("gold", "submitted", "WholeReference.model",
                      *solver_transfer.helpers(reference), solver_witness._FINITE))
    return f"""namespace Trial{index}
def sampleInput : Option (Sigma GInput) := by
  first
  | ortopia_try 60000 => exact some ⟨({param} : GParam), {data}⟩
  | exact none
def admitted : Option (Σ p : GParam, {{d : GInput p // (gold p).accepts d}}) := by
  first
  | ortopia_try 120000 =>
    let p : GParam := {param}
    let d : GInput p := {data}
    refine some ⟨p, d, ?_⟩
    dsimp only [gold, WholeReference.model, d, p]
    all_goals norm_num [{defs}]
  | exact none
def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 900000 =>
    apply Pilot.Finding.different
    intro h
    let p : GParam := {param}
    let d : GInput p := {data}
    let x : GPlan p := {decision}
    refine PlanGraph.candOnly (a := gold p) (b := submitted p) d x
      (admitted.get (by rfl)).2.property ?_ ?_ (h p)
    · dsimp only [submitted, x, d, p]
      try simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      all_goals norm_num [{defs}]
    · rintro ⟨y, hy, hp, hv⟩
      dsimp only [gold, WholeReference.model, submitted] at hp
      subst y
      dsimp only [gold, WholeReference.model, x, d, p] at hy
      all_goals norm_num [{defs}] at hy
  | exact .unknown
end Trial{index}
#print axioms Trial{index}.finding
#print axioms Trial{index}.admitted
#reduce Trial{index}.finding.status
#reduce Trial{index}.sampleInput.isSome
#reduce Trial{index}.admitted.isSome
"""
