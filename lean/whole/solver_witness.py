"""Generate small, independently audited, strict graph refutations.

Search is one-sided evidence only. A point must be in the reference domain
and attainable on one side. The proof then excludes *every* lift on the
other side. No witness ever establishes equivalence.
"""
import re

from whole import solver_inputs, solver_transfer
from whole.open_helpers import TACTIC

IMPORTS = ("Mathlib.Algebra.BigOperators.Fin", "Mathlib.Tactic.NormNum")
_FINITE = "Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.sum_univ_zero"


def _decision(reference, index):
    # For set functions, probe a point outside the unit box as well. A
    # constant function can never separate two different event restrictions.
    probes = []
    fields = solver_inputs._fields(reference, "Plan", "x")
    if len(fields) == 1 and len(fields[0].args) == 1:
        arg = solver_inputs._field("event", fields[0].args[0])
        if arg.result == "Prop" and 1 <= len(arg.args) <= 4 and all(t == "ℝ" for t in arg.args):
            point = ["0"] * len(arg.args)
            point[index % len(point)] = "(-1)"
            probes.append("exact ⟨fun e => if e " + " ".join(point) + " then 0 else 1⟩")
    number, flag = (("0", "false"), ("1", "true"), ("0", "true"), ("1", "false"))[index % 4]
    scalar = f"first | exact {number} | exact {flag} | exact () | exact ∅ | exact none | exact []"
    field = f"first | (intros; {scalar}) | exact default"
    probes += [f"({scalar})", f"(solve | constructor <;> ({field}))", f"({field})"]
    return "first | " + " | ".join(probes)


def _separate(left, direction, decision, unfold, extra=""):
    return f"""  | ortopia_try 90000 =>
    apply Pilot.Finding.different
    intro h
    let z := admitted.get (by rfl)
    let p := z.1
    let d := z.2.val
    let x : ({left} p).Raw d := by
      {decision}
    refine PlanGraph.{direction} (a := gold p) (b := submitted p) d x z.2.property ?_ ?_ (h p)
    · dsimp only [x, d, p, z, admitted, sampleInput, Option.get, gold, submitted, WholeReference.model]
      all_goals norm_num [{unfold}]
{extra}    · rintro ⟨y, hy, hp, hv⟩
      dsimp only [gold, WholeReference.model, submitted] at hp
      first
      | subst y
      | rcases y with ⟨u, aux⟩
        dsimp only at hp
        subst u
      | skip
      dsimp only [x, d, p, z, admitted, sampleInput, Option.get, gold, submitted, WholeReference.model] at hy hv
      all_goals norm_num [{unfold}] at hy hv
      all_goals
        first
        | contradiction
        | (have ht := hy (fun _ => True); simp at ht)
        | (have ht := hy.1 (fun _ => True); simp at ht)
        | (have ht := hy.2 (fun _ => True); simp at ht)
"""


def _private_domain(reference):
    # Only open definitions named directly in the pinned domain predicate.
    domain = reference.partition("accepts :=")[2].partition("feasible :=")[0]
    private = re.findall(r"(?m)^private (?:noncomputable )?def ([A-Za-z][A-Za-z0-9_]*)\s", reference)
    return [name for name in private if re.search(r"\b" + name + r"\b", domain)]


def trial(reference, pair, index, *, plan=None, finite_bool=False, evaluate=False):
    param, data = pair
    unfold = ", ".join(("gold", "submitted", "WholeReference.model",
                        *solver_transfer.helpers(reference), _FINITE))
    if finite_bool:
        unfold += ", Bool.forall_bool"
    if evaluate:
        unfold += ", min_le_left, min_le_right, le_max_left, le_max_right, min_comm, max_comm"
        if "Real.exp " in reference:
            unfold += ", Real.exp_zero"
    decision = plan or _decision(reference, index)
    private = _private_domain(reference)
    opening = f"      all_goals try ortopia_open d [{', '.join(private)}]\n" if private else ""
    preamble = TACTIC if private and index == 0 else ""
    extra = ""
    if "∃" in reference.partition("feasible :=")[2].partition("observe :=")[0]:
        # Try zero lifts only on the attainable side. The other direction
        # must still exclude every possible lift.
        extra = f"      all_goals try (refine Exists.intro 0 ?_ <;> norm_num [{unfold}])\n" * 3
    proof = (_separate("gold", "refOnly", decision, unfold, extra)
             + _separate("submitted", "candOnly", decision, unfold))
    return f"""{preamble}namespace Trial{index}
def sampleInput : Option (Sigma GInput) := by
  first
  | ortopia_try 60000 =>
    exact some ⟨({param} : GParam), {data}⟩
  | exact none
def admitted : Option (Σ p : GParam, {{d : GInput p // (gold p).accepts d}}) := by
  first
  | ortopia_try 120000 =>
    let p : GParam := {param}
    let d : GInput p := {data}
    refine some ⟨p, d, ?_⟩
    solve
    | trivial
    | dsimp only [p, d, gold, WholeReference.model]
{opening}      all_goals norm_num [{unfold}, Function.Injective] <;>
        first | decide | (intros; exact Subsingleton.elim _ _) | rfl
    | decide
  | exact none
def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
{proof}  | exact .unknown
end Trial{index}
#print axioms Trial{index}.finding
#print axioms Trial{index}.admitted
#reduce Trial{index}.finding.status
#reduce Trial{index}.sampleInput.isSome
#reduce Trial{index}.admitted.isSome
"""
