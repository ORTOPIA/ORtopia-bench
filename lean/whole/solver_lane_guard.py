"""Separate a speed rule that is also enforced for nonexistent lanes.

On a one-lane road an agent stays in place. A move out of bounds must
not trigger the minimum speed for a lane change when the reference has
a range guard. The witness uses an admissible zero relaxation coefficient.
"""
import re

from whole import solver_conjunct, solver_inputs, solver_transfer, solver_witness


IMPORTS = solver_witness.IMPORTS
TRIAL_IMPORTS = ()


def _record(items):
    return "⟨" + ", ".join(items) + "⟩"


def _constant(field, value):
    return ("fun " + "_ " * len(field.args) + "=> " if field.args else "") + value


def _proposal(reference, compiled):
    if compiled.get("observe") != "(Prod.fst x)":
        return None
    src = re.sub(r"--[^\n]*", "", reference)
    if not re.search(r"structure Decision .*extends Plan p where", src):
        return None
    parameters = solver_inputs._fields(src, "Parameter", "p")
    inputs = solver_inputs._fields(src, "Input", "d")
    plan = solver_inputs._fields(src, "Plan", "x")
    hidden = solver_inputs._fields(src, "Decision", "x")
    if not parameters or not plan or not hidden:
        return None
    if any(f.args or f.result not in solver_inputs._NAT for f in parameters):
        return None
    guarded = re.search(
        r"∀ (\w+) : (\w+), \1 ≠ 1 → (d\.\w+) (\w+) = true → 1 ≤ [^→]+ → "
        r"[^→]+ ≤ d\.\w+ \((d\.\w+) \4\) →", " ".join(src.split()))
    bound = re.search(r"(d\.\w+)\s*-\s*\w+\s*≤\s*d\.\w+ \w+", src)
    if not guarded or not bound:
        return None
    path = solver_conjunct.projection(compiled.get("feasible", ""), rf"\bInput\.{re.escape(bound[1][2:])}\b")
    if path is None:
        return None
    route = next((f for f in inputs if f.name == guarded[5] and len(f.args) == 1), None)
    if not route:
        return None
    agent, road = route.args[0], route.result
    axes = {name + " p": size for name, size in re.findall(
        r"(?m)^abbrev (\w+) \(p : Parameter\) := Fin (p\.\w+)\s*$", src)}
    if agent not in axes or road not in axes:
        return None
    sizes = {axes[agent], axes[road]}
    params = _record("1" if f.name in sizes else "0" for f in parameters)
    domain = solver_inputs._admission(src)
    positive = set(re.findall(r"0\s*<\s*(d\.\w+)", domain))
    positive.add(bound[1])
    # Enter the short-distance branch without requiring a positive speed.
    for first, variable in re.findall(r"(d\.\w+) (\w+)\s*\+\s*d\.\w+ \2\b", src):
        if variable == guarded[4]:
            positive.add(first)

    # Some models also group signal phases into two equal rings. Select
    # the first phase of each ring and prove its quotient is unchanged.
    group = re.search(r"\((d\.\w+) \w+\)\.val\s*/\s*(\d{1,3})\s*=", domain)
    fixed = {name: int(n) for name, n in re.findall(r"(?m)^abbrev (\w+) := Fin (\d{1,3})\s*$", src)}
    data = []
    for f in inputs:
        if group and f.name == group[1]:
            width = int(group[2])
            if width == 0 or fixed.get(f.result) != 2 * width or f.args != (f.result,):
                return None
            data.append(f"fun i => if i.val < {width} then 0 else {width}")
            continue
        if f.result == "Bool":
            value = "true" if f.name == guarded[3] else "false"
        elif f.result in solver_inputs._INT:
            value = "1" if f.args in ((agent,), (road,)) else "0"
        elif f.result.startswith("Finset "):
            value = "{1}" if f.result == "Finset Int" else "∅"
        elif f.result.startswith("Option "):
            value = "none"
        elif f.result in solver_inputs._REAL + solver_inputs._NAT or f.result == road or f.result in fixed:
            value = "1" if f.name in positive else "0"
        else:
            return None
        data.append(_constant(f, value))
    if not any(f.result == guarded[2] and f.args == (agent,) for f in plan):
        return None

    def fill(f):
        if f.result == "Bool":
            return _constant(f, "false")
        return _constant(f, "1" if f.result == guarded[2] else "0")

    decision = _record([_record(map(fill, plan)), *map(fill, hidden)])
    return params, _record(data), decision, path, group is not None


def applicable(reference, compiled):
    return _proposal(reference, compiled) is not None


def profile(reference, compiled):
    return "lane-guard" if applicable(reference, compiled) else None


def trial(reference, compiled, index=0):
    proposal = _proposal(reference, compiled)
    if not proposal or type(index) is not int or index < 0:
        raise ValueError("invalid lane guard trial")
    param, data, decision, path, grouped = proposal
    unfold = ", ".join((*solver_transfer.helpers(reference), "Fin.val_zero"))
    admission = _RINGS if grouped else "    norm_num [gold, WholeReference.model, d, p, Fin.forall_fin_succ]"
    return (_TRIAL.replace("Trial0", f"Trial{index}").replace("@param@", param)
            .replace("@data@", data).replace("@plan@", decision).replace("@path@", path)
            .replace("@unfold@", unfold).replace("@admit@", admission))


_RINGS = """    dsimp only [gold, WholeReference.model, d, p]
    constructor
    · intro i
      constructor
      · split <;> omega
      · intro j h
        split <;> split <;> first | rfl | omega
    · norm_num [Fin.forall_fin_succ]"""

_TRIAL = """
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open scoped BigOperators
namespace Trial0
def sampleInput : Option (Sigma GInput) := by
  first
  | ortopia_try 60000 => exact some ⟨(@param@ : GParam), @data@⟩
  | exact none
def admitted : Option (Σ p : GParam, {d : GInput p // (gold p).accepts d}) := by
  first
  | ortopia_try 550000 =>
    let p : GParam := @param@
    let d : GInput p := @data@
    refine some ⟨p, d, ?_⟩
@admit@
  | exact none
def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 1700000 =>
    apply Pilot.Finding.different
    intro h
    let p : GParam := @param@
    let d : GInput p := @data@
    let x : (gold p).Raw d := @plan@
    refine PlanGraph.refOnly (a := gold p) (b := submitted p) d x
      (admitted.get (by rfl)).2.property ?_ ?_ (h p)
    · dsimp only [gold, WholeReference.model, p, d, x]
      norm_num [@unfold@]
      all_goals norm_num [Fin.forall_fin_succ, Fin.ext_iff, Fin.val_zero, Fin.val_succ]
    · rintro ⟨⟨y,z⟩,hy,hp,hv⟩
      dsimp only [gold, WholeReference.model,submitted] at hp
      subst y
      dsimp only [submitted] at hy
      have cut := hy@path@
      norm_num [p,x,d,Fin.forall_fin_succ, Fin.ext_iff,Fin.val_zero,Fin.val_succ] at cut
  | exact .unknown
end Trial0
#print axioms Trial0.finding
#print axioms Trial0.admitted
#reduce Trial0.finding.status
#reduce Trial0.sampleInput.isSome
#reduce Trial0.admitted.isSome
"""
