"""Check strict endpoint order on a scenario-dependent optional service.

The smallest horizon has a single slot and two terminals. Use one empty
scenario, no scheduled runs and an enabled direct connection on every
ordered pair. The input must still pass the original domain predicate.
Lean checks the whole proposed plan, then rules out all reference lifts
by specializing the strict endpoint order to a diagonal connection.
"""
import re

from whole import solver_inputs, solver_transfer, solver_witness


IMPORTS = solver_witness.IMPORTS
TRIAL_IMPORTS = ()


def _record(items):
    return "⟨" + ", ".join(items) + "⟩"


def _constant(field, value):
    return ("fun " + "_ " * len(field.args) + "=> " if field.args else "") + value


def _proposal(reference, compiled):
    if compiled.get("observe") != "x":
        return None
    src = re.sub(r"--[^\n]*", "", reference)
    order = re.search(r"\(\w+\.(\w+) (\w+) (\w+) (\w+)\)\.isSome = true → "
                      r"(d\.\w+) \2 \3 \4 = true ∧ \2 < \3", " ".join(src.split()))
    if not order or "Option.some" not in compiled.get("feasible", ""):
        return None
    parameters = solver_inputs._fields(src, "Parameter", "p")
    inputs = solver_inputs._fields(src, "Input", "d")
    fields = solver_inputs._fields(src, "Plan", "x")
    if not parameters or not inputs or not fields or any(f.result not in solver_inputs._NAT for f in parameters):
        return None
    positive = set(re.findall(r"\b0\s*<\s*([pd]\.\w+)", solver_inputs._admission(src)))
    prob = re.search(r"∑\s+\w+,\s*(d\.\w+)\s+\w+\)\s*=\s*1\b", src)
    if not prob:
        return None
    axes = {name + " p": size for name, size in re.findall(
        r"(?m)^abbrev (\w+) \(p : Parameter\) := Fin (p\.\w+)\s*$", src)}
    mass = next((f for f in inputs if f.name == prob[1] and len(f.args) == 1), None)
    if not mass or mass.args[0] not in axes:
        return None
    positive.update((mass.name, axes[mass.args[0]]))
    param = _record(_constant(f, "1" if f.name in positive else "0") for f in parameters)

    def fill(f):
        if f.result == "Bool":
            return _constant(f, "true" if f.name == order[5] else "false")
        if f.result.startswith("Option "):
            return _constant(f, "some 0" if f.name == "y." + order[1] else "none")
        if f.result.startswith("Sum "):
            return _constant(f, ".inr 0")
        return _constant(f, "1" if f.name in positive else "0")

    plan = []
    projection = None
    for field in fields:
        members = solver_inputs._fields(src, field.result.split()[0], "y")
        if not members:
            return None
        domains = tuple(arg.split(":")[-1].strip() for arg in field.args)
        if domains == mass.args and any(f.name == "y." + order[1] and len(f.args) == 3
                                        and f.result.startswith("Option ") for f in members):
            projection = field.name
        plan.append(_constant(field, _record(map(fill, members))))
    if not projection:
        return None
    return param, _record(map(fill, inputs)), _record(plan), projection, order[1]


def applicable(reference, compiled):
    return _proposal(reference, compiled) is not None


def profile(reference, compiled):
    return "ordered-service" if applicable(reference, compiled) else None


def trial(reference, compiled, index=0):
    proposal = _proposal(reference, compiled)
    if not proposal or type(index) is not int or index < 0:
        raise ValueError("invalid ordered service proposal")
    param, data, plan, projection, service = proposal
    defs = ", ".join(("gold", "WholeReference.model", *solver_transfer.helpers(reference)))
    return (_TRIAL.replace("Trial0", f"Trial{index}").replace("@param@", param)
            .replace("@data@", data).replace("@plan@", plan).replace("@defs@", defs)
            .replace("@projection@", projection).replace("@service@", service))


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
    norm_num [gold, WholeReference.model, p, d, Fin.forall_fin_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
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
    · repeat' apply And.intro
      all_goals
        first
        | exact fun i => Fin.elim0 i
        | exact fun w i => Fin.elim0 i
        | (intro w u h; simp [p] at h; omega)
        | (intro w a b t; norm_num [x,d,p,Fin.sum_univ_succ,Fin.sum_univ_zero])
    · rintro ⟨y, hy, hp, hv⟩
      change y = x at hp
      subst y
      dsimp only [@defs@] at hy
      suffices ordered : ∀ w u v t, ((@projection@ w).@service@ u v t).isSome = true → u < v by
        exact lt_irrefl _ (ordered 0 0 0 0 (by rfl))
      ortopia_from hy
  | exact .unknown
end Trial0
#print axioms Trial0.finding
#print axioms Trial0.admitted
#reduce Trial0.finding.status
#reduce Trial0.sampleInput.isSome
#reduce Trial0.admitted.isSome
"""
