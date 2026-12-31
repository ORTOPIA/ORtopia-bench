"""Small rate-process countermodels for directly observed policies.

Use an affine decreasing rate law. Probe a jump with distinct current and
left-limit states, or a zero (closed) price below the positive sale interval.
Only the public admission formula specifies the required laws of the free
operators. These samples test the public interface. Stronger assumptions on
continuous-time processes could rule out some of the interpretations.
"""
import re

from whole import solver_inputs, solver_witness


TRIAL_IMPORTS = ("Mathlib.Tactic.Linarith", "Mathlib.Tactic.Ring")
IMPORTS = (*solver_witness.IMPORTS, *TRIAL_IMPORTS)


def _record(fields):
    return "⟨" + ", ".join(fields) + "⟩"


def _point(reference, compiled):
    if (compiled.get("observe") != "x"
            or compiled.get("raw_type") not in ("(GPlan p)", "(WholeReference.Plan p)")):
        return None
    params = solver_inputs._fields(reference, "Parameter", "p")
    plans = solver_inputs._fields(reference, "Plan", "x")
    inputs = solver_inputs._fields(reference, "Input", "d")
    if (len(params) != 2 or any(p.result != "Type" or p.args for p in params) or not inputs
            or not plans or any(f.result != "ℝ" for f in plans)):
        return None
    a, b = [p.name for p in params]
    accepts = solver_inputs._admission(reference)
    rows = reference.partition("feasible :=")[2].partition("observe :=")[0]
    if len(plans) == 2 and all(f.args == (a,) for f in plans):
        # Locate the inverse pair and the state whose previous value is
        # specified at the initial history. Other unary maps use identity.
        inv = re.search(r"\((d\.\w+) \((d\.\w+) (\w+)\)\) = \3\b", accepts)
        pre = re.search(r"\(d\.\w+ (x\.\w+) d\.\w+\) = 0", rows)
        if not inv or not pre or pre[1] not in {p.name for p in plans}:
            return None
        roles = {
            ((), "ℝ"): "1",
            (("ℝ",), "ℝ"): "fun t => t",
            ((), a): "false",
            ((b, "ℝ"), a): "fun _ _ => true",
            ((a + " → ℝ", a), "ℝ"): "fun f _ => f false",
            ((a + " → ℝ",), "Prop"): "fun _ => True",
            ((a, a + " → ℝ"), "ℝ"): "fun h f => if h then f true else 0",
            (("ℝ", b + " → ℝ"), "ℝ"): "fun _ f => f ()",
            (("ℝ → ℝ",), "ℝ"): "fun f => f 1",
        }
        overrides = {inv[1]: "fun t => 1-t", inv[2]: "fun t => 1-t"}
        value = _record("fun h : Bool => if h then 1 else 0" if f.name == pre[1] else "fun _ => 0" for f in plans)
        name, param = "left-limit", "⟨Bool, Unit⟩"
    elif len(plans) == 1 and plans[0].args == (a, b, "ℝ"):
        bound = re.search(r"\bd\.\w+ < (d\.\w+)\b", accepts)
        if not bound or "sSup" not in accepts or " ∨ " not in rows:
            return None
        roles = {
            ((), "ℝ"): "1",
            ((a, "ℝ"), "ℝ"): "fun _ x => 2-x",
            ((b, "ℝ"), "ℝ"): "fun _ _ => 0",
            (("ℝ", "ℝ → ℝ"), "Prop"): "fun _ _ => True",
            (("ℝ", "ℝ → ℝ"), "ℝ"): "fun t f => t*f 0",
            (("ℝ", "ℝ → ℝ", "ℝ → ℝ"), "ℝ"): "fun _ f g => f 0 * g 0",
            ((b + " → Prop",), "Prop"): "fun event => event ()",
            ((b + " → ℝ",), "ℝ"): "fun f => f ()",
            ((a,), "ℝ"): "fun _ => 1",
        }
        overrides = {bound[1]: "2"}
        name, param, value = "closure-price", "⟨Unit, Unit⟩", "⟨fun _ _ _ => 0⟩"
    else:
        return None
    # Only fixed templates selected by field types enter the generated terms.
    if any((f.args, f.result) not in roles for f in inputs):
        return None
    data = _record(overrides.get(f.name, roles[f.args, f.result]) for f in inputs)
    return name, param, data, value


def profile(reference, compiled):
    point = _point(reference, compiled)
    return point[0] if point else None


def applicable(reference, compiled):
    return profile(reference, compiled) is not None


# Interpolate two prices. Their revenue gap is t(1-t)(x-y)^2.
# The benchmark 1 is attained at price 1 since x(2-x) = 1-(x-1)^2.
_PRICE = """    refine ⟨?_,⟨1, by norm_num⟩,?_,?_⟩
    · intro x xl xh
      constructor <;> linarith
    · intro x y t xl xh yl yh tl th
      refine ⟨t*x+(1-t)*y,⟨?_,?_⟩,?_,?_⟩
      · nlinarith [mul_nonneg tl (sub_nonneg.mpr xl), mul_nonneg (sub_nonneg.mpr th) (sub_nonneg.mpr yl)]
      · nlinarith [mul_nonneg tl (sub_nonneg.mpr xh), mul_nonneg (sub_nonneg.mpr th) (sub_nonneg.mpr yh)]
      · ring
      · nlinarith only [mul_nonneg (mul_nonneg tl (sub_nonneg.mpr th)) (sq_nonneg (x-y))]
    · symm
      refine IsGreatest.csSup_eq ⟨⟨fun _ => 1, ?_⟩, ?_⟩
      · norm_num
      · rintro _ ⟨f, rfl⟩
        dsimp only
        split <;> (try split) <;> nlinarith only [sq_nonneg (f 0-1)]
"""
_LEFT = """    all_goals repeat' first | apply And.intro | (intro) | assumption
"""


def trial(reference, compiled, index=0):
    point = _point(reference, compiled)
    if not point or type(index) is not int or index < 0:
        raise ValueError("invalid rate trial")
    kind, par, inp, plan = point
    admit = _PRICE if kind == "closure-price" else _LEFT
    return f"""namespace Trial{index}
def sampleInput : Option (Sigma GInput) := by
  first
  | ortopia_try 50000 =>
    let p : GParam := {par}
    let d : GInput p := {inp}
    exact some ⟨p,d⟩
  | exact none
def admitted : Option (Σ p : GParam, {{d : GInput p // (gold p).accepts d}}) := by
  first
  | ortopia_try 700000 =>
    let z := sampleInput.get (by rfl)
    refine some ⟨z.1, z.2, ?_⟩
    dsimp only [gold, WholeReference.model, z, sampleInput, Option.get]
    all_goals norm_num
{admit}  | exact none
def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 400000 =>
    apply Pilot.Finding.different
    intro h
    let z := admitted.get (by rfl)
    let p := z.1
    let d := z.2.val
    let x : (gold p).Raw d := {plan}
    refine PlanGraph.refOnly (a := gold p) (b := submitted p) d x z.2.property ?_ ?_ (h p)
    · dsimp only [gold, WholeReference.model, x, d, p, z, admitted, sampleInput, Option.get]
      all_goals norm_num [Bool.forall_bool]
    · rintro ⟨y, hy, hp, _⟩
      dsimp only [gold, WholeReference.model, submitted] at hp
      subst y
      dsimp only [gold, WholeReference.model, submitted, x, d, p, z, admitted, sampleInput, Option.get] at hy
      all_goals norm_num [Bool.forall_bool] at hy
      all_goals specialize hy 0 le_rfl
      all_goals norm_num at hy
  | exact .unknown
end Trial{index}
#print axioms Trial{index}.finding
#print axioms Trial{index}.admitted
#reduce Trial{index}.finding.status
#reduce Trial{index}.sampleInput.isSome
#reduce Trial{index}.admitted.isSome
"""
