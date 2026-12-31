"""Test a recurrence whose zero column records the state before service.

Use one attended unit of work in one slot, and retain the full observable
plan. A padded auxiliary table must not charge the service duration against
the initial completion. Lean rules out every auxiliary lift.
"""
import re

from whole import solver_inputs, solver_witness
from whole.open_helpers import TACTIC


IMPORTS = solver_witness.IMPORTS


def _record(values):
    return "⟨" + ", ".join(values) + "⟩"


def _proposal(reference, compiled):
    if (compiled.get("observe") != "(Prod.fst x)" or "Fin.castSucc" not in compiled.get("feasible", "")
            or "abbrev Parameter := Nat" not in reference):
        return None
    service = re.search(r"\(x\.(\w+) \w+ \w+ (\w+)\)\s*\*\s*d\.(\w+) \2\b", reference)
    zero = re.search(r"x\.(\w+) \w+ 0\s*=\s*0\b", reference)
    origin = re.search(r"x\.(\w+) 0\s*=\s*0\b", reference)
    if not service or not zero or not origin:
        return None
    src = re.sub(r"--[^\n]*", "", reference)
    fields = solver_inputs._fields(src, "Plan", "x")
    inputs = solver_inputs._fields(src, "Input", "d")
    axis = next((f.args for f in fields if f.name == "x." + service[1]), ())
    if len(axis) != 3 or axis[1] != axis[2] or axis[0] == axis[1] or not inputs:
        return None
    if any(f.result not in solver_inputs._NAT + solver_inputs._REAL for f in inputs):
        return None

    def term(f, value):
        return ("fun " + "_ " * len(f.args) + "=> " if f.args else "") + value

    plan = []
    outer, inner, _ = axis
    for f in fields:
        if f.name[2:] in (zero[1], origin[1]):
            plan.append("fun " + "_ " * (len(f.args)-1) + "i => (i.val : ℝ)")
        elif f.result == "Bool":
            if f.args == (outer, inner, outer):
                plan.append("fun _ _ l => decide (l.val = 1)")
            else:
                active = f.args == (inner, inner) or f.name[2:] == service[1]
                plan.append(term(f, "true" if active else "false"))
        elif f.result in solver_inputs._REAL:
            plan.append(term(f, "1" if f.args == (inner, inner) else "0"))
        else:
            return None
    roles = (service[1], service[3], zero[1], origin[1])
    return _record(term(f, "1") for f in inputs), _record(plan), roles


def applicable(reference, compiled):
    return _proposal(reference, compiled) is not None


def profile(reference, compiled):
    return "initial-completion" if applicable(reference, compiled) else None


def trial(reference, compiled, index=0):
    proposal = _proposal(reference, compiled)
    if not proposal or type(index) is not int or index < 0:
        raise ValueError("invalid initial completion trial")
    data, plan, roles = proposal
    names = re.findall(r"^private def (\w+)\s", reference, re.M)
    opening = f"      all_goals slots_open d [{', '.join(names)}]\n" if names else ""
    preamble = TACTIC.replace("ortopia_open", "slots_open").replace("OrtopiaOpen", "SlotsOpen")
    trial = _TRIAL.replace("@id@", str(index)).replace("@data@", data).replace("@plan@", plan)
    for key, name in zip(("service", "duration", "complete", "start"), roles):
        trial = trial.replace("@" + key + "@", name)
    return (preamble if names else "") + trial.replace("@open@", opening)


_TRIAL = """
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open scoped BigOperators
namespace Trial@id@
private theorem slotCast {n : ℕ} (i : Fin n) : i.castSucc.val = i.val := rfl
private theorem slotLast (n : ℕ) : (Fin.last n).val = n := rfl
def sampleInput : Option (Sigma GInput) := by
  first
  | ortopia_try 60000 => exact some ⟨(1 : GParam), @data@⟩
  | exact none
def admitted : Option (Σ p : GParam, {d : GInput p // (gold p).accepts d}) := by
  first
  | ortopia_try 550000 =>
    let p : GParam := 1
    let d : GInput p := @data@
    refine some ⟨p, d, ?_⟩
    norm_num [p,d,gold,WholeReference.model]
  | exact none
def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 1700000 =>
    apply Pilot.Finding.different
    intro h
    let p : GParam := 1
    let d : GInput p := @data@
    let x : (gold p).Raw d := @plan@
    refine PlanGraph.refOnly (a := gold p) (b := submitted p) d x
      (admitted.get (by rfl)).2.property ?_ ?_ (h p)
    · dsimp only [p,d,x,gold,WholeReference.model]
@open@      all_goals try simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      all_goals norm_num [Fin.forall_fin_succ, Fin.sum_univ_succ, Fin.sum_univ_zero,
         slotCast, Fin.val_zero, Fin.val_succ, slotLast]
      all_goals decide
    · rintro ⟨⟨y,z⟩,hy,hp,hv⟩
      dsimp only [gold, WholeReference.model, submitted] at hp
      subst y
      dsimp only [submitted] at hy
      have link : ∀ (b : Fin (p+1)) (i j : Fin p), z.2.1 b i.castSucc j =
          if WholeReference.Plan.@service@ x b i j then 1 else 0 := by ortopia_from hy
      have bound : ∀ b (i : Fin (p+1)), i.val < p →
          WholeReference.Plan.@complete@ x b i ≥ WholeReference.Plan.@start@ x i +
          ∑ j : Fin p, WholeReference.Input.@duration@ d j * (z.2.1 b i j : ℝ) := by ortopia_from hy
      have bad := bound 0 (Fin.castSucc (0 : Fin p)) (by decide)
      simp only [link] at bad
      norm_num [x,d,p,Fin.sum_univ_succ,Fin.sum_univ_zero,slotCast] at bad
  | exact .unknown
end Trial@id@
#print axioms Trial@id@.finding
#print axioms Trial@id@.admitted
#reduce Trial@id@.finding.status
#reduce Trial@id@.sampleInput.isSome
#reduce Trial@id@.admitted.isSome
"""
