"""Separate a functional reference from a projection with variable cost.

Try two private completions of a zero public decision. Changing a priced
auxiliary and its linked slack can change the objective without changing the
decision. This is evidence about the exact graph only. It need not affect the
optimum. Lean checks admission, feasibility of both completions, and the
contradiction with a unique reference value, without evaluating that value.
"""
import re

from whole import solver_inputs, solver_witness


IMPORTS = solver_witness.IMPORTS


def _product(t):
    """Split one binary product, keeping the compiler's tuple grouping."""
    t = solver_inputs._unparen(t)
    depth = 0
    for i, c in enumerate(t):
        depth += (c == "(") - (c == ")")
        if depth == 0 and c == "×":
            return t[:i].strip(), t[i+1:].strip()
    return None


def _constant(field, value):
    return ("fun " + "_ " * len(field.args) + "=> " if field.args else "") + value


def _point(reference, compiled):
    raw = compiled.get("raw_type", "")
    cost = compiled.get("value", "")
    if (compiled.get("observe") != "(Prod.fst x)" or "Prod.snd x" not in cost
            or not 1 <= raw.count("×") <= 24
            or not re.search(r"\bobserve\s*:=\s*fun\s+\w+\s+(\w+)\s*=>\s*\1\s+value\b", reference)):
        return None
    root = _product(raw)
    if not root or solver_inputs._unparen(root[0]) != "GPlan p":
        return None
    params = solver_inputs._fields(reference, "Parameter", "p")
    inputs = solver_inputs._fields(reference, "Input", "d")
    plans = solver_inputs._fields(reference, "Plan", "x")
    if (not params or not inputs or not plans
            or any(f.args or f.result not in solver_inputs._NAT for f in params)
            or any(f.result != "ℝ" for f in inputs + plans)):
        return None

    # Build both the tuple pattern and the corresponding projection names.
    # Only fixed literals, tuple structure and arities enter the Lean terms.
    fields = []

    def visit(t, proj):
        pair = _product(t)
        if pair:
            left = visit(pair[0], f"(Prod.fst {proj})")
            right = visit(pair[1], f"(Prod.snd {proj})")
            return f"({left}, {right})"
        fields.append(solver_inputs._field(proj, t))
        return "{}"

    shape = visit(root[1], "(Prod.snd x)")
    if any(f.result not in (*solver_inputs._NAT, "ℝ") or len(f.args) > 8 for f in fields):
        return None
    priced = [f for f in fields if f.result == "ℝ" and f.name in cost]
    if not priced:
        return None
    target = priced[-1]
    vary = {target.name}
    for row in compiled.get("feasible", "").split("∧"):
        if target.name in row and " = " in row:
            links = [f.name for f in fields if f.result == "ℝ" and f.args == target.args
                     and f.name not in cost and f.name in row]
            if len(links) == 1:
                vary.add(links[0])
                break
    aux = shape.format(*(_constant(f, "t" if f.name in vary else "0") for f in fields))
    accepts = solver_inputs._admission(reference)
    par = ", ".join("1" if re.search(r"0\s*<\s*" + re.escape(f.name) + r"\b", accepts) else "0"
                    for f in params)
    inp = ", ".join(_constant(f, "1" if "(WholeReference.Input." + f.name[2:] + " d)" in cost else "0")
                    for f in inputs)
    plan = ", ".join(_constant(f, "0") for f in plans)
    return f"⟨{par}⟩", f"⟨{inp}⟩", f"(⟨{plan}⟩, {aux})"


def applicable(reference, compiled):
    return _point(reference, compiled) is not None


def trial(reference, compiled, index=0):
    point = _point(reference, compiled)
    if not point or type(index) is not int or index < 0:
        raise ValueError("invalid projected cost trial")
    par, inp, witness = point
    finite = solver_witness._FINITE
    return f"""namespace Trial{index}
def sampleInput : Option (Sigma GInput) := by
  first
  | ortopia_try 60000 =>
    let p : GParam := {par}
    let d : GInput p := {inp}
    exact some ⟨p,d⟩
  | exact none
def admitted : Option (Σ p : GParam, {{d : GInput p // (gold p).accepts d}}) := by
  first
  | ortopia_try 120000 =>
    let z := sampleInput.get (by rfl)
    refine some ⟨z.1, z.2, ?_⟩
    dsimp only [gold, WholeReference.model, z, sampleInput, Option.get]
    all_goals norm_num [{finite}]
  | exact none
def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 500000 =>
    apply Pilot.Finding.different
    intro h
    let z := admitted.get (by rfl)
    let p := z.1
    let d := z.2.val
    let mk : ℝ → (submitted p).Raw d := fun t => {witness}
    refine (fun (good : ∀ u : ℝ, 0 ≤ u → (submitted p).feasible d (mk u)) => ?_) ?_
    · have go (u : ℝ) (hu : 0 ≤ u) :=
        ((h p).2 d z.2.property ((submitted p).observe d (mk u))
          ((submitted p).value d (mk u))).mpr ⟨mk u, good u hu, rfl, rfl⟩
      obtain ⟨a, _, ha, va⟩ := go 0 (le_refl _)
      obtain ⟨b, _, hb, vb⟩ := go 1 (by norm_num)
      have eq : a = b := ha.trans hb.symm
      have clash := va.symm.trans ((congrArg ((gold p).value d) eq).trans vb)
      dsimp only [submitted, mk, d, p, z, admitted, sampleInput, Option.get] at clash
      all_goals norm_num [{finite}] at clash
    · intro u hu
      dsimp only [submitted, mk, d, p, z, admitted, sampleInput, Option.get]
      all_goals norm_num [{finite}, hu]
  | exact .unknown
end Trial{index}
#print axioms Trial{index}.finding
#print axioms Trial{index}.admitted
#reduce Trial{index}.finding.status
#reduce Trial{index}.sampleInput.isSome
#reduce Trial{index}.admitted.isSome
"""
