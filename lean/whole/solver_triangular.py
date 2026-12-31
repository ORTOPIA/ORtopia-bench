"""Vary the strict upper triangle of a nested time-indexed decision.

A triangular sum or bound need not constrain the entire *observed* matrix.
The witness uses two slots, nonnegative lower-triangular entries and one
negative entry above the diagonal. Only a verified plan on one side plus
exclusion of all matching plans on the other side distinguishes the models.
"""
import re

from whole import solver_inputs as inputs, solver_witness
from whole.open_helpers import TACTIC


IMPORTS = solver_witness.IMPORTS


def _term(f, body):
    return "(fun " + "_ " * len(f.args) + "=> " + body + ")" if f.args else body


def _ctor(fields):
    return "⟨" + ", ".join(fields) + "⟩"


def _proposal(reference, compiled):
    if compiled.get("observe") != "x" or "sSup" not in compiled.get("feasible", ""):
        return None
    plan = inputs._fields(reference, "Plan", "x")
    params = inputs._fields(reference, "Parameter", "p")
    fields = inputs._fields(reference, "Input", "d")
    if not params or not fields or any(f.args or f.result not in inputs._NAT for f in params):
        return None
    # Locate the all-entries nonnegativity predicate in the pinned reference.
    nested = [f for f in plan if not f.args and re.fullmatch(r"[A-Za-z]\w* p", f.result)]
    if not nested or any(f.result != nested[0].result for f in nested):
        return None
    struct = nested[0].result.split()[0]
    cols = inputs._fields(reference, struct, "v")
    if not cols or not all(f.result == "ℝ" for f in cols):
        return None
    matrix = next((f for f in cols if len(f.args) == 2 and f.args[0] == f.args[1]), None)
    if not matrix:
        return None
    axis = matrix.args[0].split()[0]
    size = re.search(r"abbrev " + re.escape(axis) + r" \(p : Parameter\) := Fin (p\.\w+)", reference)
    pred = re.search(r"private def ([A-Za-z][A-Za-z0-9_]*)[^\n]*\(\w+ : " + re.escape(struct)
                     + r" p\) : Prop :=\s*([^:]*?)0 ≤ \w+\." + re.escape(matrix.name[2:]) + r"\b", reference)
    if not size or not pred:
        return None
    admission = inputs._admission(reference)
    reciprocal = re.search(r"1\s*/\s*d\.\w+\s*-\s*(d\.\w+)", admission)
    positive = set(re.findall(r"0\s*<\s*(d\.\w+)", admission))
    positive.update(re.findall(r"(d\.\w+)\s*=\s*d\.\w+\s*\*", admission))
    data = []
    for f in fields:
        if f.result == "Prop":
            body = "True"
        elif f.result in inputs._REAL:
            body = "1/2" if reciprocal and f.name == reciprocal[1] else "1" if f.name in positive else "0"
        else:
            return None
        data.append(_term(f, body))
    values = []
    for f in plan:
        if f in nested:
            values.append(_ctor(["(fun i j => if i.val < j.val then -1 else 0)"
                                 if f == nested[0] and g == matrix else _term(g, "0") for g in cols]))
        elif f.result in inputs._REAL:
            values.append(_term(f, "0"))
        else:
            return None
    return dict(param=_ctor(["2" if f.name == size[1] else "0" for f in params]),
                data=_ctor(data), plan=_ctor(values), predicate=pred[1])


def applicable(reference, compiled):
    return _proposal(reference, compiled) is not None


def trial(reference, compiled, index=0):
    proposal = _proposal(reference, compiled)
    if not proposal or type(index) is not int or index < 0:
        raise ValueError("invalid triangular trial")
    opening = TACTIC.replace("ortopia_open", "triangular_open").replace("OrtopiaOpen", "TriangularOpen")
    src = _TRIAL.replace("@id@", str(index))
    for key, value in proposal.items():
        src = src.replace("@" + key + "@", value)
    return opening + src


_TRIAL = """namespace Trial@id@
def sampleInput : Option (Sigma GInput) := by
  first
  | ortopia_try 60000 => exact some ⟨(@param@ : GParam), @data@⟩
  | exact none

def admitted : Option (Σ p : GParam, {d : GInput p // (gold p).accepts d}) := by
  first
  | ortopia_try 200000 =>
    let p : GParam := @param@
    let d : GInput p := @data@
    refine some ⟨p, d, ?_⟩
    norm_num [gold, WholeReference.model, d, p]
    all_goals repeat' first | apply And.intro | exact ⟨1, by norm_num⟩
  | exact none

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 600000 =>
    apply Pilot.Finding.different
    intro h
    let p : GParam := @param@
    let d : GInput p := @data@
    let x : (submitted p).Raw d := @plan@
    refine PlanGraph.candOnly (a := gold p) (b := submitted p) d x
      (admitted.get (by rfl)).2.property ?_ ?_ (h p)
    · dsimp only [submitted, x, d, p]
      all_goals norm_num [Fin.forall_fin_succ, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_succ]
    · rintro ⟨y, hy, hp, hv⟩
      dsimp only [gold, submitted, WholeReference.model] at hp
      subst y
      dsimp only [gold, WholeReference.model] at hy
      triangular_open hy [@predicate@]
      norm_num [x, d, p, Fin.forall_fin_succ, Fin.val_succ] at hy
      all_goals
        have bad : (0 : ℝ) ≤ -1 := by ortopia_from hy
        norm_num at bad
  | exact .unknown
end Trial@id@
#print axioms Trial@id@.finding
#print axioms Trial@id@.admitted
#reduce Trial@id@.finding.status
#reduce Trial@id@.sampleInput.isSome
#reduce Trial@id@.admitted.isSome
"""
