"""Probe public deviations when no associated device is online.

Select an indexed zero rule guarded by nonexistence. Keep its two axes
nonempty, add a disabled device, and give that field a unit
deviation. Use a quadratic cost for an even convex non-affine penalty.
The original data and both feasible sets still have to pass kernel checks.
"""
import re

from whole import solver_inputs


IMPORTS = ("Mathlib.Algebra.BigOperators.Fin", "Mathlib.Tactic.Linarith", "Mathlib.Tactic.NormNum")
_INACTIVE = re.compile(
    r"¬\s*∃[^\n]+?\)\s*→\s*∀\s+\w+,\s*(x\.\w+)\s+\w+\s+\w+\s+\w+\s*=\s*0"
)
_EVEN = re.compile(r"let\s+(\w+)\s*:=\s*(d\.\w+)\s+\w+\s+\w+\s+convexOn\b")
_AXIS = re.compile(r"(?m)^abbrev (\w+) \(p : Parameter\) := Fin (p\.\w+)\b")


def _record(fields):
    return "⟨" + ", ".join(fields) + "⟩"


def _point(reference, compiled):
    if (compiled.get("observe") != "x"
            or compiled.get("raw_type") not in ("(GPlan p)", "(WholeReference.Plan p)")):
        return None
    inactive = _INACTIVE.search(reference)
    penalty = _EVEN.search(reference)
    if not inactive or not penalty or inactive[1][2:] not in compiled.get("feasible", ""):
        return None
    params = solver_inputs._fields(reference, "Parameter", "p")
    plan = solver_inputs._fields(reference, "Plan", "x")
    inputs = solver_inputs._fields(reference, "Input", "d")
    if (not params or any(f.result != "Nat" or f.args for f in params)
            or any(f.result != "ℝ" for f in plan)):
        return None
    axes = {name + " p": dim for name, dim in _AXIS.findall(reference)}
    target = next((f for f in plan if f.name == inactive[1]), None)
    cost = next((f for f in inputs if f.name == penalty[2]), None)
    if (not target or len(target.args) != 3 or target.args[-1] != "Bool"
            or not cost or cost.args[-1:] != ("ℝ",) or cost.result != "ℝ"):
        return None
    keep = {axes.get(arg) for arg in target.args[:2]}
    devices = [f for f in inputs if f.result == "Bool" and f.args[-1:] == (target.args[1],)]
    assigned = [f for f in inputs if f.result == target.args[0] and len(f.args) == 1]
    keep.update(axes.get(f.args[0]) for f in assigned if any(g.args[:1] == f.args for g in devices))
    if None in keep or any(f.result not in ("ℝ", "Bool") and axes.get(f.result) not in keep for f in inputs):
        return None

    fixed = re.search(r"between \((d\.\w+) \w+ \w+\.isSome false\) \((x\.\w+) \w+ \w+\)", reference)

    def term(f):
        if f == target:
            return "fun _ _ sign => if sign then 1 else 0"
        if f == cost:
            return "fun " + "_ " * (len(f.args)-1) + "z => z^2"
        constant = "false" if f.result == "Bool" else "1" if fixed and f.name in fixed.groups() else "0"
        return ("fun " + "_ " * len(f.args) + "=> " if f.args else "") + constant

    point = _record("1" if f.name in keep else "0" for f in params)
    return point, _record(map(term, inputs)), _record(map(term, plan))


def applicable(reference, compiled):
    return _point(reference, compiled) is not None


def source(reference, compiled):
    point = _point(reference, compiled)
    if not point:
        raise ValueError("missing inactive coordinate or penalty")
    # No identifier or formula from the submission is emitted.
    param, data, plan = point
    return _PROOF.replace("@param@", param).replace("@data@", data).replace("@plan@", plan)


_PROOF = """
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 920000 =>
    apply Pilot.Finding.different
    intro h
    let p : GParam := @param@
    let d : GInput p := @data@
    let x : GPlan p := @plan@
    refine PlanGraph.candOnly (a := gold p) (b := submitted p) d x ?_ ?_ ?_ (h p)
    · refine ⟨by decide, fun _ => ⟨le_rfl, le_rfl, le_rfl⟩, ?_, ?_, ?_⟩
      · intro g
        exact le_rfl
      · intro e
        exact Fin.elim0 e
      · intro n q
        refine ⟨?_,?_,?_⟩
        · intro a b w _ _ hw hu
          change (w*a+(1-w)*b)^2 ≤ w*a^2+(1-w)*b^2
          nlinarith only [mul_nonneg (mul_nonneg hw (sub_nonneg.mpr hu)) (sq_nonneg (a-b))]
        · intro a
          exact neg_sq a
        · rintro ⟨a,b,hf⟩
          change ∀ t : ℝ, t^2 = a*t+b at hf
          linarith [hf 0, hf 1, hf (-1)]
    · dsimp only [submitted, d, x, p]
      all_goals norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_zero]
    · rintro ⟨y,hy,hp,_⟩
      dsimp only [gold,WholeReference.model,submitted] at hp
      subst y
      refine one_ne_zero (show (1:ℝ) = 0 from hy.1.2.2 0 0 ?_ true)
      rintro ⟨g,_,ho⟩
      exact Bool.false_ne_true ho
  | exact .unknown
end
#print axioms finding
#reduce finding.status
"""
