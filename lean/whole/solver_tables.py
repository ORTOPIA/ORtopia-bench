"""Find visible table entries omitted by a summation mask.

Two small witnesses exercise a forbidden self-loop and a nonzero amount
on a disabled edge. The latter supports fixed coordinates of an input
vector copied to the first layer of a dependent table. Proofs use the
original domain and rule out every lift of the same public decision.
"""
import re

from whole import solver_inputs, solver_witness
from whole.open_helpers import TACTIC


IMPORTS = solver_witness.IMPORTS
_DIAGONAL = re.compile(r"\bx\.(\w+) (\w+) (\w+) \3\s*=\s*false\b")
_MASK = re.compile(r"\bd\.(\w+) (\w+) (\w+)\s*=\s*false\s*→\s*x\.(\w+) \2 \3 \w+\s*=\s*0\b")
_PIN = re.compile(r"\b(x\.\w+) (d\.\w+)\s*=\s*(\d{1,5})\b")


def _record(values):
    return "⟨" + ", ".join(values) + "⟩"


def _constant(f, value):
    return ("fun " + "_ " * len(f.args) + "=> " if f.args else "") + value


def _diagonal(reference, params, inputs, fields):
    match = _DIAGONAL.search(reference)
    if not match or any(f.args or f.result not in solver_inputs._NAT for f in params):
        return None
    column = "x." + match[1]
    if not any(f.name == column and f.result == "Bool" and len(f.args) == 3
               and f.args[1] == f.args[2] for f in fields):
        return None
    # Keep an interior vertex when a table already has two endpoints.
    shifted = set(re.findall(r"Fin\s*\((p\.\w+)\s*\+\s*1\)", reference))
    shifted -= set(re.findall(r"Fin\s*\((p\.\w+)\s*\+\s*2\)", reference))
    sizes = _record("0" if f.name in shifted else "1" for f in params)
    values = []
    for f in inputs + fields:
        if f.name == column:
            values.append("fun _ i j => decide (i.val = 0 ∧ j.val = 0)")
            continue
        if f.result == "Bool":
            value = "false"
        elif f.result in solver_inputs._REAL + solver_inputs._NAT:
            value = "1" if f.name.startswith("d.") and len(f.args) <= 1 else "0"
        else:
            return None
        values.append(_constant(f, value))
    return ("self-loop", sizes, _record(values[:len(inputs)]), _record(values[len(inputs):]),
            _LOOP_PROOF.replace("@field@", match[1]))


def _disabled(reference, params, inputs, fields):
    match = _MASK.search(reference)
    if not match or any(f.result not in solver_inputs._NAT for f in params):
        return None
    edge = next((f for f in fields if f.name == "x." + match[4]), None)
    mask = next((f for f in inputs if f.name == "d." + match[1]), None)
    if (not edge or not mask or mask.result != "Bool" or len(edge.args) != 3
            or edge.result not in solver_inputs._REAL or edge.args[:2] != mask.args):
        return None
    sizes = _record(_constant(f, "2" if f.args else "1") for f in params)
    values = {edge.name: _constant(edge, "1")}
    # Give a unit conversion to flow coefficients, even on absent edges.
    for factor in re.findall(r"(d\.\w+)\s*\*\s*" + re.escape(edge.name) + r"\b", reference):
        values[factor] = "1"
    pins = _PIN.findall(reference)
    if pins:
        if len(pins) != 2 or pins[0][0] != pins[1][0] or pins[0][1] == pins[1][1]:
            return None
        vector = pins[0][0]
        values[pins[0][1]], values[pins[1][1]] = "0", "1"
        first, second = int(pins[0][2]), int(pins[1][2])
        entry = f"(if k.val = 0 then {first} else {second})"
        values[vector] = "fun k => " + entry
        for table, _ in re.findall(r"(x\.\w+) 0 (\w+)\s*=\s*" + re.escape(vector) + r" \2\b", reference):
            values[table] = f"fun l k => if l.val = 0 then {entry} else 0"
        for _, bound in re.findall(r"\b\w+ (\w+)\s*≤\s*(d\.\w+) \1\b", reference):
            values[bound] = "fun _ => " + str(max(first, second))
    for f in inputs + fields:
        if f.name in values:
            continue
        if f.result == "Bool":
            v = "false"
        elif f.result in solver_inputs._REAL + solver_inputs._NAT:
            v = "1" if f.name.startswith("d.") and f.result in solver_inputs._NAT else "0"
        else:
            return None
        values[f.name] = _constant(f, v)
    proof = _MASK_PROOF.replace("@guard@", match[1]).replace("@field@", match[4])
    return ("disabled-edge", sizes, _record(values[f.name] for f in inputs),
            _record(values[f.name] for f in fields), proof)


def _proposal(reference, compiled):
    if compiled.get("observe") != "x":
        return None
    source = re.sub(r"--[^\n]*", "", reference)
    params = solver_inputs._fields(source, "Parameter", "p")
    inputs = solver_inputs._fields(source, "Input", "d")
    fields = solver_inputs._fields(source, "Plan", "x")
    if not (params and inputs and fields):
        return None
    rows = compiled.get("feasible", "")
    if "≠" in rows:
        proposal = _diagonal(source, params, inputs, fields)
        if proposal:
            return proposal
    if "if " in rows and "∑" in rows:
        return _disabled(source, params, inputs, fields)
    return None


def profile(reference, compiled):
    p = _proposal(reference, compiled)
    return p[0] if p else None


def applicable(reference, compiled):
    return profile(reference, compiled) is not None


def trial(reference, compiled, index=0):
    proposal = _proposal(reference, compiled)
    if not proposal or type(index) is not int or index < 0:
        raise ValueError("invalid table probe")
    _, param, data, plan, proof = proposal
    names = solver_witness._private_domain(reference)
    opening = f"    all_goals tables_open d [{', '.join(names)}]\n" if names else ""
    preamble = TACTIC.replace("ortopia_open", "tables_open").replace("OrtopiaOpen", "TablesOpen")
    body = _TRIAL.replace("@id@", str(index)).replace("@open@", opening)
    for key, value in (("param", param), ("data", data), ("plan", plan), ("proof", proof)):
        body = body.replace("@" + key + "@", value)
    return (preamble if names else "") + body


_LOOP_PROOF = """      have row : ∀ t i, WholeReference.Plan.@field@ x t i i = false := by ortopia_from hy
      have bad := row 0 0
      cases bad"""

_MASK_PROOF = """      have row : ∀ i j k, WholeReference.Input.@guard@ d i j = false →
          WholeReference.Plan.@field@ x i j k = 0 := by ortopia_from hy
      have bad : (1 : ℝ) = 0 := by
        first
        | exact row (.inl 0) (.inr 0) 0 rfl
        | exact row 0 0 0 rfl
      exact one_ne_zero bad"""

_TRIAL = """
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open scoped BigOperators
namespace Trial@id@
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
    dsimp only [p, d, gold, WholeReference.model]
@open@    all_goals norm_num [Fin.forall_fin_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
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
    · dsimp only [p, d, x, submitted]
      all_goals try simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      all_goals norm_num [Fin.forall_fin_succ, Fin.sum_univ_succ, Fin.sum_univ_zero,
        Fin.val_zero, Fin.val_succ]
      all_goals decide
    · rintro ⟨y, hy, hp, hv⟩
      dsimp only [gold, WholeReference.model, submitted] at hp
      subst y
      dsimp only [gold, WholeReference.model] at hy
      try simp only [forall_and] at hy
@proof@
  | exact .unknown
end Trial@id@
#print axioms Trial@id@.finding
#print axioms Trial@id@.admitted
#reduce Trial@id@.finding.status
#reduce Trial@id@.sampleInput.isSome
#reduce Trial@id@.admitted.isSome
"""
