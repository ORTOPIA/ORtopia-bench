"""Test whether a masked route leaves forbidden public edges unconstrained.

The two-leg network has one request and one vehicle. Each leg can serve
its request between the corresponding terminals. Setting every public
edge bit also selects a forbidden self-loop. This is a valid separating
plan only if the submitted model admits it and the reference forbids it.
"""
import re

from whole import solver_inputs, solver_witness
from whole.open_helpers import TACTIC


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
    edge = re.search(r"(d\.\w+) (\w+) (\w+) = false → (x\.\w+) \2 \3 \w+ = false", " ".join(src.split()))
    if not edge:
        return None
    rows = compiled.get("feasible", "")
    if "Input." + edge[1][2:] not in rows or "Plan." + edge[4][2:] not in rows:
        return None
    node = re.search(r"abbrev (\w+) \(p : Parameter\) := Sum \(Fin 4\) \((\w+) p\)", src)
    if not node or not re.search(rf"abbrev {node[2]} \(p : Parameter\) := \w+ p × Bool", src):
        return None
    params = solver_inputs._fields(src, "Parameter", "p")
    data = solver_inputs._fields(src, "Input", "d")
    plan = solver_inputs._fields(src, "Plan", "x")
    if not params or any(f.args or f.result not in solver_inputs._NAT for f in params):
        return None
    nodes = (node[1] + " p",) * 2
    if not any(f.name == edge[1] and f.args == nodes and f.result == "Bool" for f in data):
        return None
    if not any(f.name == edge[4] and f.args[:2] == nodes and len(f.args) == 3
               and f.result == "Bool" for f in plan):
        return None
    if any(f.result not in solver_inputs._REAL + solver_inputs._NAT + ("Bool",) for f in data + plan):
        return None
    positive = set(re.findall(r"0\s*<\s*(d\.\w+)", solver_inputs._admission(src)))
    unit = set(re.findall(r"1\s*≤\s*(x\.\w+)", src))

    def fill(f):
        if f.name == edge[1]:
            return _ROUTE
        if f.result == "Bool":
            return _constant(f, "true" if f.name == edge[4] else "false")
        return _constant(f, "1" if f.name in positive or f.name in unit else "0")

    return (_record("1" for _ in params), _record(map(fill, data)),
            _record(map(fill, plan)), edge[1], edge[4])


def applicable(reference, compiled):
    return _proposal(reference, compiled) is not None


def profile(reference, compiled):
    return "forbidden-loop" if applicable(reference, compiled) else None


def trial(reference, compiled, index=0):
    proposal = _proposal(reference, compiled)
    if not proposal or type(index) is not int or index < 0:
        raise ValueError("invalid masked route trial")
    param, data, decision, allowed, chosen = proposal
    domain = solver_inputs._admission(reference)
    private = re.findall(r"^private (?:noncomputable )?def ([A-Za-z][A-Za-z0-9_]*)\s", reference, re.M)
    names = [name for name in private if re.search(rf"\b{name}\b", domain)]
    opening = f"route_open d [{', '.join(names)}]" if names else "skip"
    preamble = TACTIC.replace("ortopia_open", "route_open").replace("OrtopiaOpen", "RouteOpen")
    body = (_TRIAL.replace("Trial0", f"Trial{index}").replace("@param@", param)
            .replace("@data@", data).replace("@plan@", decision).replace("@open@", opening)
            .replace("@allowed@", allowed).replace("@chosen@", chosen))
    return (preamble if names else "") + body


_ROUTE = """fun i j => Sum.elim (fun a => Sum.elim (fun _ => false)
      (fun b => decide (a.val = if b.2 then 2 else 0)) j)
      (fun b => Sum.elim (fun a => decide (a.val = if b.2 then 3 else 1)) (fun _ => false) j) i"""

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
private theorem slotLast : (3 : Fin 4).val = 3 := rfl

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
    dsimp only [gold,WholeReference.model]
    @open@
    norm_num [d,p, allSum, Prod.forall, Fin.forall_fin_succ, Fin.val_succ, Fin.val_zero, Bool.forall_bool, Sum.elim]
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
      simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_succ,Fin.sum_univ_zero]
      all_goals norm_num [slotLast, allSum, Prod.forall, Fin.forall_fin_succ, Fin.val_succ, Fin.val_zero, Bool.forall_bool, Sum.elim]
      all_goals decide
    · rintro ⟨y, hy, hp, hv⟩
      change y = x at hp
      subst y
      dsimp only [gold,WholeReference.model] at hy
      suffices off : ∀ i j k, @allowed@ i j = false → @chosen@ i j k = false by
        have impossible := off (.inl 0) (.inl 0) 0 (by rfl)
        cases impossible
      ortopia_from hy
  | exact .unknown
end Trial0
#print axioms Trial0.finding
#print axioms Trial0.admitted
#reduce Trial0.finding.status
#reduce Trial0.sampleInput.isSome
#reduce Trial0.admitted.isSome
"""
