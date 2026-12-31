"""Seek reversed public complementarity indicators on an empty allocation.

Use two nodes and the two required oriented pairs. With zero quantities,
a unit of slack must be covered by the correct Boolean channel. Even if
the optimum is unaffected, observable labels cannot be silently permuted.
"""
import re

from whole import solver_inputs, solver_witness
from whole.open_helpers import TACTIC


IMPORTS = solver_witness.IMPORTS
TRIAL_IMPORTS = ()


def _record(terms):
    return "⟨" + ", ".join(terms) + "⟩"


def _term(field, body):
    return ("fun " + "_ " * len(field.args) + "=> " if field.args else "") + body


def _proposal(reference, compiled):
    rows = compiled.get("feasible", "")
    if compiled.get("observe") != "x" or "Option.none" not in rows:
        return None
    src = re.sub(r"--[^\n]*", "", reference)
    params = solver_inputs._fields(src, "Parameter", "p")
    data = solver_inputs._fields(src, "Input", "d")
    plan = solver_inputs._fields(src, "Plan", "x")
    pair = re.search(r"∃!\s+\w+,\s*(d\.\w+) \w+ = \w+ ∧ (d\.\w+) \w+ = \w+", src)
    if not pair or not params or not plan:
        return None
    endpoints = {f.name: f for f in data}
    if pair[1] not in endpoints or pair[2] not in endpoints:
        return None
    origin = endpoints[pair[1]]
    if len(origin.args) != 1:
        return None
    arc = origin.args[0]
    gate = next((f for f in plan if f.result == "Bool" and len(f.args) == 3
                 and f.args[0] == arc and f.args[1].startswith("Option ") and f.args[-1] == "Bool"), None)
    if not gate or not any(f.args == gate.args and f.result in solver_inputs._REAL for f in data):
        return None
    axes = set()
    for index in (origin.result, arc):
        m = re.fullmatch(r"(\w+) p", index)
        if not m:
            return None
        alias = re.search(rf"(?m)^abbrev {m[1]} \(p : Parameter\) := Fin (p\.\w+)\s*$", src)
        if not alias:
            return None
        axes.add(alias[1])
    if len(axes) != 2:
        return None
    if not all(f.result in solver_inputs._NAT for f in params):
        return None
    domain = solver_inputs._admission(src)
    param = _record(_term(f, "2" if f.name in axes else "0") for f in params)
    # Keep an unconstrained unary coefficient negative and all demands at zero.
    inputs = []
    for f in data:
        if f.name == pair[1]:
            inputs.append("fun i => i")
        elif f.name == pair[2]:
            inputs.append("fun i => if i.val = 0 then 1 else 0")
        elif f.result == "Bool":
            inputs.append(_term(f, "false"))
        elif f.result in solver_inputs._REAL:
            if f.args == gate.args or re.search(rf"\b{re.escape(f.name)}\s*≠\s*0", domain):
                value = "1"
            elif f.args == (arc,) and not re.search(rf"0\s*≤\s*{re.escape(f.name)}\b", domain):
                value = "(-1)"
            else:
                value = "0"
            inputs.append(_term(f, value))
        elif f.result in solver_inputs._NAT or f.result == arc:
            inputs.append(_term(f, "0"))
        else:
            return None
    # Give only the upper Boolean channel a unit of slack. Lean checks
    # both the submitted constraints and impossibility in the reference.
    decision = []
    for f in plan:
        if f == gate:
            decision.append("fun _ _ b => b")
        elif f.result == "Bool":
            decision.append(_term(f, "false"))
        elif f.result in solver_inputs._NAT + solver_inputs._REAL:
            decision.append(_term(f, "0"))
        else:
            return None
    return param, _record(inputs), _record(decision)


def applicable(reference, compiled):
    return _proposal(reference, compiled) is not None


def profile(reference, compiled):
    return "paired-gate" if applicable(reference, compiled) else None


def trial(reference, compiled, index=0):
    proposal = _proposal(reference, compiled)
    if not proposal or type(index) is not int or index < 0:
        raise ValueError("invalid paired gate trial")
    param, data, plan = proposal
    delegate = re.search(r"(?m)^\s*([A-Za-z][A-Za-z0-9_]*)\.model p\s*$", reference)
    ns = delegate[1] if delegate else "WholeReference"
    defs = ", ".join(dict.fromkeys(("WholeReference.model", ns + ".model")))
    private = re.findall(r"(?m)^private (?:noncomputable )?def ([A-Za-z][A-Za-z0-9_]*)\s", reference)
    names = ", ".join(ns + "." + name for name in private)
    opening = f"gates_open hy [{names}]" if names else "skip"
    body = (_TRIAL.replace("Trial0", f"Trial{index}").replace("@param@", param)
            .replace("@data@", data).replace("@plan@", plan).replace("@defs@", defs)
            .replace("@indices@", solver_witness._FINITE).replace("@open@", opening))
    preamble = TACTIC.replace("ortopia_open", "gates_open").replace("OrtopiaOpen", "GatesOpen")
    return (preamble if names else "") + body


_TRIAL = """
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open scoped BigOperators
namespace Trial0
private theorem allOptions {α : Type} (P : Option α → Prop) :
    (∀ h, P h) ↔ P none ∧ (∀ i, P (some i)) := by
  constructor
  · exact fun h => ⟨h none, fun i => h (some i)⟩
  · rintro ⟨a,b⟩ (_|i)
    · exact a
    · exact b i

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
    dsimp only [gold, @defs@]
    norm_num [d, p, @indices@, ExistsUnique, Fin.ext_iff]
    all_goals decide
  | exact none
def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 1700000 =>
    apply Pilot.Finding.different
    intro h
    let p : GParam := @param@
    let d : GInput p := @data@
    let x : (submitted p).Raw d := @plan@
    refine PlanGraph.candOnly (a := gold p) (b := submitted p) d x
      (admitted.get (by rfl)).2.property ?_ ?_ (h p)
    · dsimp only [submitted]
      norm_num [d, p, x, @indices@, allOptions]
    · rintro ⟨y, hy, hp, hv⟩
      change y = x at hp
      subst y
      dsimp only [gold, @defs@] at hy
      @open@
      norm_num [d, p, x, @indices@, allOptions] at hy
  | exact .unknown
end Trial0
#print axioms Trial0.finding
#print axioms Trial0.admitted
#reduce Trial0.finding.status
#reduce Trial0.sampleInput.isSome
#reduce Trial0.admitted.isSome
"""
