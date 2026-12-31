"""Separate lifted schedules whose timing inequalities lose an endpoint.

Both probes start with a plan in the reference graph. The ordered-link
probe fixes the observable operations, leaving *all* hidden choices free.
The clock probe excludes every lift by combining an initial value and a
covariance margin at local time zero. Lean checks domain membership, the
full feasible witness and exclusion on the other side.
"""
import re
from textwrap import indent

from whole import solver_inputs, solver_transfer, solver_witness


IMPORTS = solver_witness.IMPORTS
_ENDPOINT = re.compile(
    r"(d\.\w+)\s+(\w+)\.val\.2\s*-\s*(d\.\w+)\s+\2\.val\.1\s*-\s*(d\.\w+)"
)
_ORDERED = re.compile(
    r"abbrev (\w+) \(p : Parameter\) := \{(\w+) : (\w+) p × \3 p // \2\.1 < \2\.2\}"
)
_CLOCK = re.compile(
    r"(d\.\w+)\s*≤\s*\((d\.\w+)\s*\+\s*(\w+)\.val\s*:\s*Nat\)\s*→\s*"
    r"\(\2\s*\+\s*\3\.val\s*:\s*Nat\)\s*≤\s*(d\.\w+)\s*→\s*"
    r"\w+\s+(d\.\w+)\s+\((d\.\w+) \3\)\s*\+\s*\w+ 0\s*-\s*(d\.\w+) \3 0\s*≤\s*-(d\.\w+)"
)


def _record(items):
    return "⟨" + ", ".join(items) + "⟩"


def _constant(f, value):
    return ("fun " + "_ " * len(f.args) + "=> " if f.args else "") + value


def _edge(reference):
    timing, ordered = _ENDPOINT.search(reference), _ORDERED.search(reference)
    layout = re.search(r"abbrev Plan \(p : Parameter\) := (.*) → (\w+) p", reference)
    if not timing or not ordered or not layout or timing[1] == timing[3]:
        return None
    extended = re.search(r"structure (\w+) \(p : Parameter\) extends " + layout[2] + r" p where", reference)
    if not extended:
        return None
    axes = dict(re.findall(r"abbrev (\w+) \(p : Parameter\) := Fin (p\.\w+)", reference))
    if ordered[3] not in axes:
        return None
    sizes = {axes[k]: "1" for k in re.findall(r"(\w+) p", layout[1]) if k in axes}
    sizes[axes[ordered[3]]] = "2"
    params = solver_inputs._fields(reference, "Parameter", "p")
    if not params or any(f.args or f.result not in solver_inputs._NAT for f in params):
        return None
    positive = set(re.findall(r"0\s*<\s*(d\.\w+)", solver_inputs._admission(reference)))
    # Equal starts, earlier finishes, a positive buffer. Make the two
    # standalone tasks independent by turning off every linking indicator.
    positive.update((timing[1], timing[4]))
    data = []
    for f in solver_inputs._fields(reference, "Input", "d"):
        if f.result == "Bool":
            value = "false"
        elif f.result in solver_inputs._NAT:
            value = "2"
        elif f.result in solver_inputs._REAL:
            value = "1" if f.name in positive else "0"
        else:
            return None
        data.append(_constant(f, value))
    operations = []
    for f in solver_inputs._fields(reference, layout[2], "v"):
        value = "0"
        if f.result == "Bool":
            value = "true" if f.args == (ordered[3] + " p",) else "false"
        operations.append(_constant(f, value))
    if not operations or not data:
        return None
    plan = [_record(operations)]
    for field in solver_inputs._fields(reference, extended[1], "v"):
        sub = solver_inputs._fields(reference, field.result.split()[0], "a")
        if not sub:
            return None
        default = _record(_constant(f, "false" if f.result == "Bool" else "0") for f in sub)
        plan.append(_constant(field, default))
    arity = len(layout[1].split(" → "))
    defs = ", ".join(solver_transfer.helpers(reference))
    return dict(param=_record(sizes.get(f.name, "0") for f in params), data=_record(data),
                plan="fun " + "_ " * arity + "=> " + _record(plan),
                admit="    norm_num [gold, WholeReference.model, p, d]",
                proof=_EDGE.replace("@link@", ordered[1]).replace("@defs@", defs))


def _clock(reference):
    window = _CLOCK.search(reference)
    origin = re.search(r"x\.\w+ 0\s*=\s*(d\.\w+)", reference)
    unit = re.search(r"(x\.\w+) \w+ (\w+) (\w+)\s*-\s*if \2\s*=\s*\3 then 1 else 0", reference)
    if not window or not origin or not unit or "def psd " not in reference:
        return None
    params = solver_inputs._fields(reference, "Parameter", "p")
    if not params or any(f.args or f.result not in solver_inputs._NAT for f in params):
        return None
    lo, offset, _, hi, fraction, covariance, target, slack = window.groups()
    inputs = solver_inputs._fields(reference, "Input", "d")
    decision = solver_inputs._fields(reference, "Decision", "x")
    stage = next((f.args[0] for f in inputs if f.name == covariance and f.args), "")
    if not re.fullmatch(r"\w+ p", stage) or not decision:
        return None
    aliases = {name: (arg, body) for name, arg, body in re.findall(
        r"(?m)^abbrev (\w+)(?:\s+\((\w+) : (?:Parameter|Nat)\))?\s*:=\s*(.+)$", reference)}
    admission = solver_inputs._admission(reference)
    active = set(re.findall(r"(?:0\s*<|1\s*≤)\s*(d\.\w+)", admission))
    active.add(offset)
    fractions = set(re.findall(r"(d\.\w+)\s*<\s*1\b", admission))
    values = []
    for field in inputs + decision:
        f = solver_inputs._resolve(field, aliases)
        if f.result not in solver_inputs._NAT + solver_inputs._REAL:
            return None
        if f.name in (covariance, unit[1]):
            if len(f.args) < 2:
                return None
            values.append("fun " + "_ " * (len(f.args)-2) + "i j => if i = j then 1 else 0")
        else:
            value = "1/2" if f.name in fractions else "1" if f.name in active else "0"
            values.append(_constant(f, value))
    proof = _CLOCK_PROOF.replace("@eye@", indent(_EYE, " " * 8))
    for key, value in (("lo", lo), ("hi", hi), ("origin", origin[1]), ("frac", fraction),
                       ("cov", covariance), ("target", target), ("slack", slack), ("stage", stage)):
        proof = proof.replace("@" + key + "@", value)
    return dict(param=_record("0" for _ in params), data=_record(values[:len(inputs)]),
                plan=_record(values[len(inputs):]), proof=proof,
                admit=indent(_EYE, " " * 4) + _FLAT)


def profile(reference, compiled):
    if compiled.get("observe") != "(Prod.fst x)":
        return None
    rows = compiled.get("feasible", "")
    if "Subtype.val" in rows and _edge(reference):
        return "link-endpoint"
    if "Real.sqrt" in rows and _clock(reference):
        return "window-offset"
    return None


def applicable(reference, compiled):
    return profile(reference, compiled) is not None


def trial(reference, compiled, index=0):
    name = profile(reference, compiled)
    if name is None or type(index) is not int or index < 0:
        raise ValueError("invalid timing trial")
    proposal = _edge(reference) if name == "link-endpoint" else _clock(reference)
    result = _TRIAL.replace("@index@", str(index))
    for key, value in proposal.items():
        result = result.replace("@" + key + "@", value)
    return result


_EDGE = """    · dsimp only [x, d, p, gold, WholeReference.model, WholeReference.feasible]
      norm_num [@defs@, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.forall_fin_succ]
    · rintro ⟨⟨y,z⟩, hy, hp, hv⟩
      dsimp only [gold, WholeReference.model, submitted] at hp
      subst y
      dsimp only [x, d, p, submitted] at hy
      norm_num [Fin.forall_fin_succ, forall_and] at hy
      all_goals
        have none : ∀ _ : WholeReference.@link@ p, False := by ortopia_from hy
        exact none ⟨(0,1), by decide⟩"""

_EYE = """have eye {n : ℕ} : WholeReference.psd (n := n) (fun i j => if i = j then 1 else 0) := by
  constructor
  · intro i j
    simp [eq_comm]
  · intro z
    unfold WholeReference.dot
    apply Finset.sum_nonneg
    intro i _
    simp [WholeReference.act, ite_mul, mul_self_nonneg]"""

_FLAT = """
    have flat {n : ℕ} : WholeReference.psd (n := n) (fun _ _ => 0) := by
      simp [WholeReference.psd,WholeReference.sym,WholeReference.dot,WholeReference.act]
    norm_num [gold, WholeReference.model, p, d, eye, flat]"""

_CLOCK_PROOF = """    · dsimp only [p,d,x,gold,WholeReference.model]
      refine ⟨rfl,fun t => ⟨?_, ?_⟩⟩
      ·
@eye@
        exact eye
      · norm_num [WholeReference.bordered, WholeReference.psd, WholeReference.sym,
          WholeReference.dot, WholeReference.act]
    · rintro ⟨y, hy, hp, hv⟩
      dsimp only [submitted] at hy
      have initial : y.2.1 0 = @origin@ 0 := by ortopia_from hy
      have signal : ∀ t : WholeReference.@stage@, @lo@ ≤ (t.val : ℝ) ∧ (t.val : ℝ) ≤ @hi@ →
          y.2.1 t.val + Real.sqrt (@cov@ t 0 0 * @frac@ / (1-@frac@)) ≤
             @target@ t 0 - @slack@ := by ortopia_from hy
      specialize signal 0
      norm_num [initial,p,d] at signal"""

_TRIAL = """
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open scoped BigOperators
namespace Trial@index@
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
@proof@
  | exact .unknown
end Trial@index@
#print axioms Trial@index@.finding
#print axioms Trial@index@.admitted
#reduce Trial@index@.finding.status
#reduce Trial@index@.sampleInput.isSome
#reduce Trial@index@.admitted.isSome
"""
