"""Test for a spurious fixed initial value in a lifted schedule.

Choose one resource at its unique starting location, no demands and no
subsequent events. A public nonnegative state may then retain a positive
initial value. Lean verifies this witness and excludes all hidden lifts
that would preserve the same public plan.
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
    if compiled.get("observe") != "(Prod.fst x)":
        return None
    src = re.sub(r"--[^\n]*", "", reference)
    if not re.search(r"structure Decision .*extends Plan p where", src):
        return None
    parameters = solver_inputs._fields(src, "Parameter", "p")
    inputs = solver_inputs._fields(src, "Input", "d")
    plan = solver_inputs._fields(src, "Plan", "x")
    hidden = solver_inputs._fields(src, "Decision", "x")
    if not parameters or not hidden or any(f.args or f.result not in solver_inputs._NAT for f in parameters):
        return None

    # The initial location has the type Resource → Location. The time
    # index has a distinguished zero even when there are no later events.
    initial = re.search(r"=\s*true\s*↔\s*\w+\s*=\s*(d\.\w+)\s+\w+", src)
    if not initial:
        return None
    start = next((f for f in inputs if f.name == initial[1] and len(f.args) == 1), None)
    if not start:
        return None
    resource, location = start.args[0], start.result
    axes = {name + " p": bound for name, bound in re.findall(
        r"(?m)^abbrev (\w+) \(p : Parameter\) := Fin (p\.\w+)\s*$", src)}
    if resource not in axes or location not in axes:
        return None
    singletons = {axes[resource], axes[location]}
    padded = {name + " p" for name in re.findall(
        r"(?m)^abbrev (\w+) \(p : Parameter\) := Fin \(p\.\w+\s*\+\s*1\)", src)}
    rows = " ".join(re.sub(r"[()]", " ", compiled.get("feasible", "")).split())
    state = next((f for f in plan if len(f.args) == 2 and f.args[0] == resource
                  and f.args[1] in padded and f.result in solver_inputs._REAL
                  and re.search(rf"0\s*≤\s*{re.escape(f.name)}\b", src)
                  and re.search(rf"Plan\.{re.escape(f.name[2:])} Prod\.fst x \w+ 0\b", rows)), None)
    if not state:
        return None
    params = _record("1" if f.name in singletons else "0" for f in parameters)
    positive = set(re.findall(r"0\s*<\s*(d\.\w+)", solver_inputs._admission(src)))
    data = []
    for f in inputs:
        if f.result == "Bool":
            value = "false"
        elif f.result in solver_inputs._REAL + solver_inputs._NAT or f.result == location:
            value = "1" if f.name in positive else "0"
        else:
            return None
        data.append(_constant(f, value))

    def fill(f):
        if f.result == "Bool":
            return _constant(f, "true" if f.args == state.args + (location,) else "false")
        return _constant(f, "1" if f == state else "0")

    if any(f.result not in solver_inputs._NAT + solver_inputs._REAL + ("Bool",) for f in plan + hidden):
        return None
    decision = _record([_record(map(fill, plan)), *map(fill, hidden)])
    return params, _record(data), decision, state.name[2:]


def applicable(reference, compiled):
    return _proposal(reference, compiled) is not None


def profile(reference, compiled):
    return "initial-wait" if applicable(reference, compiled) else None


def trial(reference, compiled, index=0):
    proposal = _proposal(reference, compiled)
    if not proposal or type(index) is not int or index < 0:
        raise ValueError("invalid initial state trial")
    param, data, decision, state = proposal
    unfold = ", ".join((*solver_transfer.helpers(reference), "Fin.forall_fin_succ",
                        "Fin.sum_univ_succ", "Fin.sum_univ_zero", "allSum", "Fintype.sum_sum_type"))
    return (_TRIAL.replace("Trial0", f"Trial{index}").replace("@param@", param)
            .replace("@data@", data).replace("@plan@", decision).replace("@state@", state)
            .replace("@unfold@", unfold))


_TRIAL = """
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open scoped BigOperators
namespace Trial0

private theorem allSum {α β : Type} (P : α ⊕ β → Prop) :
    (∀ x, P x) ↔ (∀ i, P (.inl i)) ∧ (∀ j, P (.inr j)) := by
  constructor
  · exact fun h => ⟨fun i => h (.inl i), fun j => h (.inr j)⟩
  · rintro ⟨l,r⟩ (i|j)
    · exact l i
    · exact r j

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
    norm_num [gold, WholeReference.model, d, p, Function.Injective, Fin.forall_fin_succ, allSum]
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
    · dsimp only [gold, WholeReference.model, x, d, p]
      norm_num [@unfold@]
    · rintro ⟨⟨y,z⟩,hy,hp,hv⟩
      dsimp only [gold,WholeReference.model,submitted] at hp
      subst y
      dsimp only [submitted] at hy
      suffices bound : ∀ k, WholeReference.Plan.@state@ x.toPlan k 0 = 0 by
        have bad := bound 0
        norm_num [x, d, p] at bad
      ortopia_from hy
  | exact .unknown
end Trial0
#print axioms Trial0.finding
#print axioms Trial0.admitted
#reduce Trial0.finding.status
#reduce Trial0.sampleInput.isSome
#reduce Trial0.admitted.isSome
"""
