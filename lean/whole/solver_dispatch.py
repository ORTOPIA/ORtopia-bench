"""Probe resource ceilings which may be vacuous on empty product axes.

Use one resource and a single interior time cell. Set the initial quantity
at a finite upper bound and the increment to one, leaving unrelated axes
empty. Only a verified domain proof and a separation of the entire observed
graph certify that a bound was strengthened.
"""
import re

from whole import solver_inputs, solver_witness
from whole.open_helpers import TACTIC


IMPORTS = solver_witness.IMPORTS
_CEILING = re.compile(
    r"\b(d\.\w+) (\w+)\s*\+\s*(x\.\w+) \2\s*≤\s*(\d{1,4})\b"
)
_ALIAS = re.compile(r"^abbrev (\w+) \(p : Parameter\)\s*:=\s*Fin (p\.\w+)\s*$", re.M)
_PRIVATE = re.compile(r"^private def ([A-Za-z][A-Za-z0-9_]*)\s", re.M)


def _record(values):
    return "⟨" + ", ".join(values) + "⟩"


def _proposal(reference, compiled):
    if compiled.get("observe") != "x" or "≤" not in compiled.get("feasible", ""):
        return None
    params = solver_inputs._fields(reference, "Parameter", "p")
    inputs = solver_inputs._fields(reference, "Input", "d")
    plan = solver_inputs._fields(reference, "Plan", "x")
    if not params or any(f.args or f.result not in solver_inputs._NAT for f in params):
        return None
    names = {f.name for f in params}
    axes = {alias + " p": key for alias, key in _ALIAS.findall(reference) if key in names}
    axes.update({"Fin " + key: key for key in names})
    fields = {f.name: f for f in inputs + plan}
    if any(f.result not in ("ℝ", "Real", "Nat", "ℕ", "Bool") for f in fields.values()):
        return None
    for start, _, added, ceiling in _CEILING.findall(reference):
        if start not in fields or added not in fields:
            continue
        args = fields[start].args
        if len(args) != 1 or args != fields[added].args or args[0] not in axes:
            continue
        row = axes[args[0]]
        for mark in plan:
            if mark.result != "Bool" or len(mark.args) != 2 or mark.args[0] != args[0]:
                continue
            slot = axes.get(mark.args[1])
            if slot is None or slot == row:
                continue
            sizes = {row: "1", slot: "3"}

            def value(f):
                if f == mark:
                    return "fun _ j => decide (j.val = 1)"
                if f.result == "Bool":
                    v = "false"
                elif f.name == start:
                    v = str(int(ceiling))
                elif f.name == added:
                    v = "1"
                elif f.name.startswith("d.") and not f.args:
                    v = "1" if f.result in solver_inputs._NAT else sizes[slot]
                elif f.name.startswith("x.") and f.args == args:
                    v = sizes[slot]
                else:
                    v = "0"
                return ("fun " + "_ " * len(f.args) + "=> " if f.args else "") + v

            return (_record(sizes.get(f.name, "0") for f in params),
                    _record(map(value, inputs)), _record(map(value, plan)),
                    start[2:], added[2:], str(int(ceiling)))
    return None


def applicable(reference, compiled):
    return _proposal(reference, compiled) is not None


def trial(reference, compiled, index=0):
    proposal = _proposal(reference, compiled)
    if proposal is None or type(index) is not int or index < 0:
        raise ValueError("invalid resource ceiling trial")
    names = ", ".join(_PRIVATE.findall(reference))
    preamble = TACTIC.replace("ortopia_open", "dispatch_open").replace("OrtopiaOpen", "DispatchOpen")
    opening = f"      all_goals dispatch_open d [{names}]\n" if names else ""
    result = _TRIAL.replace("@index@", str(index)).replace("@opening@", opening)
    for key, value in zip(("param", "data", "plan", "start", "added", "bound"), proposal):
        result = result.replace(f"@{key}@", value)
    return (preamble if names else "") + result


_TRIAL = """
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
namespace Trial@index@
def sampleInput : Option (Sigma GInput) := by
  first
  | ortopia_try 60000 =>
    exact some ⟨(@param@ : GParam), @data@⟩
  | exact none
def admitted : Option (Σ p : GParam, {d : GInput p // (gold p).accepts d}) := by
  first
  | ortopia_try 300000 =>
    let p : GParam := @param@
    let d : GInput p := @data@
    refine some ⟨p, d, ?_⟩
    dsimp only [p, d, gold, WholeReference.model]
    all_goals norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
  | exact none
def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 1700000 =>
    apply Pilot.Finding.different
    intro h
    let z := admitted.get (by rfl)
    let p := z.1
    let d := z.2.val
    let x : (gold p).Raw d := @plan@
    refine PlanGraph.refOnly (a := gold p) (b := submitted p) d x z.2.property ?_ ?_ (h p)
    · dsimp only [x, d, p, z, admitted, sampleInput, Option.get, gold, WholeReference.model]
@opening@      all_goals try simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      all_goals norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ,
        Fin.sum_univ_zero, le_max_iff, Fin.val_succ, Fin.val_zero]
    · rintro ⟨y, hy, hp, hv⟩
      dsimp only [gold, WholeReference.model, submitted] at hp
      subst y
      dsimp only [submitted] at hy
      have limit : ∀ b, WholeReference.Input.@start@ d b + WholeReference.Plan.@added@ x b ≤ @bound@ := by
        try simp only [div_one] at hy
        ortopia_from hy
      dsimp only [x, d, p, z, admitted, sampleInput, Option.get] at limit
      norm_num [Fin.forall_fin_succ] at limit
  | exact .unknown
end Trial@index@
#print axioms Trial@index@.finding
#print axioms Trial@index@.admitted
#reduce Trial@index@.finding.status
#reduce Trial@index@.sampleInput.isSome
#reduce Trial@index@.admitted.isSome
"""
