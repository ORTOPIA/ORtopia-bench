"""Separate graphs by changing a reference-only eligibility flag.

Compare two admissible inputs. A feasible reference plan at one input
is sent through the submitted graph, where the same lift must still work
at the other input. Only the public plan needs to survive the switch:
the submitted objective may change. Lean checks this by definitional
equality of the actual feasibility and observation maps.
"""
import re

from whole import solver_inputs as inputs, solver_transfer, solver_witness


IMPORTS = solver_witness.IMPORTS


def _record(fields, values):
    def term(f):
        val = values.get(f.name, "false" if f.result == "Bool" else "0")
        return ("fun " + "_ " * len(f.args) + "=> " if f.args else "") + val
    return "⟨" + ", ".join(map(term, fields)) + "⟩"


def _proposal(reference, compiled):
    if compiled.get("observe") != "x":
        return None
    params = inputs._fields(reference, "Parameter", "p")
    data = inputs._fields(reference, "Input", "d")
    plan = inputs._fields(reference, "Plan", "x")
    if (not params or not data or not plan or any(f.args or f.result != "Nat" for f in params)
            or any(f.result not in {"Bool", "ℝ", "Nat"} or len(f.args) > 5 for f in data + plan)):
        return None
    text = " ".join(reference.split())
    guards = [f for f in data if f.result == "Bool" and len(f.args) == 1
              and re.search(re.escape(f.name) + r" \w+ = true", text)
              and not re.search(r"WholeReference\.Input\." + re.escape(f.name[2:]) + r"\b",
                                compiled.get("feasible", ""))]
    if len(guards) != 1:
        return None
    # Unit dimensions. Enable all allowed links except forbidden self
    # transitions. Try a unit rate and unit upper bounds on binary uses.
    values = {}
    for f in data:
        name = re.escape(f.name)
        if f.result == "Bool":
            if not re.search(name + r" (\w+) \1 = false", text):
                values[f.name] = "true"
        elif (re.search(r"0 < " + name + r"\b", text)
              or not f.args and re.search(r"≤ " + name + r"\s*\*\s*bit\b", text)):
            values[f.name] = "1"
    chosen, used = {}, set()
    for f in plan:
        if f.result != "Bool" or f.args in used or len(f.args) >= 2 and f.args[0] == f.args[1]:
            continue
        used.add(f.args)
        chosen[f.name] = "true"
    other = {**values, guards[0].name: "false"}
    if values == other:
        return None
    return {"param": _record(params, {f.name: "1" for f in params}),
            "input": _record(data, values), "changed": _record(data, other), "plan": _record(plan, chosen)}


def applicable(reference, compiled):
    return _proposal(reference, compiled) is not None


def trial(reference, compiled, index=0):
    point = _proposal(reference, compiled)
    if not point or type(index) is not int or index < 0:
        raise ValueError("invalid eligibility switch")
    point.update(finite=solver_witness._FINITE, defs=", ".join(solver_transfer.helpers(reference)) or "gold")
    body = _TRIAL.replace("Trial@", f"Trial{index}")
    for name, term in point.items():
        body = body.replace(f"@{name}@", term)
    return body


_TRIAL = """namespace Trial@
def sampleInput : Option (Sigma GInput) := by
  first
  | ortopia_try 80000 =>
    let p : GParam := @param@
    let d : GInput p := @input@
    exact some ⟨p,d⟩
  | exact none
def admitted : Option (Σ p : GParam, {d : GInput p // (gold p).accepts d}) := by
  first
  | ortopia_try 180000 =>
    let z := sampleInput.get (by rfl)
    refine some ⟨z.1,z.2,?_⟩
    dsimp only [z, sampleInput, Option.get, gold, WholeReference.model]
    all_goals norm_num [@finite@]
  | exact none
def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 1500000 =>
    apply Pilot.Finding.different
    intro h
    let z := admitted.get (by rfl)
    let p := z.1
    let d := z.2.val
    let d' : GInput p := @changed@
    let x : GPlan p := @plan@
    refine (fun (hd' : (gold p).accepts d') (hx : (gold p).feasible d x) => ?_) ?dom ?plan
    case dom =>
      dsimp only [d',p,z,admitted,sampleInput,Option.get,gold,WholeReference.model]
      all_goals norm_num [@finite@]
    case plan =>
      dsimp only [x,d,p,z,admitted,sampleInput,Option.get,gold,WholeReference.model]
      all_goals norm_num [@defs@, @finite@]
    obtain ⟨y,hy,hp,hv⟩ := ((h p).2 d z.2.property _ _).mp ⟨x,hx,rfl,rfl⟩
    refine (fun (hy' : (submitted p).feasible d' y) (hp' : (submitted p).observe d' y = x) =>
      ?_) ?still ?observed
    case still => exact hy
    case observed => exact hp
    obtain ⟨a,ha,he,_⟩ := ((h p).2 d' hd' x ((submitted p).value d' y)).mpr ⟨y,hy',hp',rfl⟩
    change a = x at he
    subst a
    dsimp only [x,d',p,z,admitted,sampleInput,Option.get,gold,WholeReference.model] at ha
    norm_num [@defs@, @finite@] at ha
  | exact .unknown
end Trial@
#print axioms Trial@.finding
#print axioms Trial@.admitted
#reduce Trial@.finding.status
#reduce Trial@.sampleInput.isSome
#reduce Trial@.admitted.isSome
"""
