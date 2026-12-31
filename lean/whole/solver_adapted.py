"""Test stationarity imposed on the entire public decision rule.

Use one depot and one wait that ends the horizon. The plan changes its
acceptance set only after termination. An unrestricted stationarity row
can rule out that public plan even when the realized actions are identical.
This certificate concerns the exact plan graph. Optimal rewards may agree.
"""
import re


IMPORTS = ("Mathlib.Algebra.BigOperators.Fin", "Mathlib.Tactic.NormNum")
_MODEL = re.compile(r"(?m)^abbrev Plan \(p : Parameter\) := ([A-Za-z][A-Za-z0-9_]*)\.Plan p\b")
_STATIONARY = re.compile(
    r"\(x\s+([A-Za-z_]\w*)\s+([A-Za-z_]\w*)\)\s*=\s*\(x\s+\(?0\)?\s+\2\)"
)


def _wrapper(reference, compiled):
    model = _MODEL.search(reference)
    if (model and compiled.get("observe") == "x"
            and compiled.get("raw_type") in ("(GPlan p)", "(WholeReference.Plan p)")
            and model[1] + ".model p" in reference
            and _STATIONARY.search(compiled.get("feasible", ""))):
        return model[1]
    return None


def applicable(reference, compiled):
    return _wrapper(reference, compiled) is not None


def source(reference, compiled):
    ns = _wrapper(reference, compiled)
    if ns is None:
        raise ValueError("expected a time-indexed policy with a stationarity row")
    # Only a namespace from the pinned reference is interpolated.
    return _PROOF.replace("@family@", ns)


_PROOF = """
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

open @family@

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 540000 =>
    apply Pilot.Finding.different
    intro h
    let point : GParam := ⟨0, 1, 1⟩
    let request : GInput point := ⟨0, ∅, 1, 1, fun _ _ => 0, fun _ => 1, fun _ => [], ∅⟩
    let plan : GPlan point := fun k _ => ⟨if k = 0 then ∅ else {0}, 0⟩
    refine PlanGraph.refOnly (a := gold point) (b := submitted point) request plan ?_ ?_ ?_ (h point)
    · refine ⟨by decide, by norm_num [request,point], ⟨1,by decide,by norm_num [request]⟩,
              fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
      · intro i j hij
        exact (hij (Subsingleton.elim (α := Fin 1) i j)).elim
      · intro pattern
        norm_num [request,point,O,Fin.sum_univ_succ]
      · refine ⟨[], by simp, ?_, ?_⟩
        · simp [request]
        · norm_num [travel,request]
      · norm_num [request,point,O,Fin.sum_univ_succ]
      · intro o
        norm_num [request]
    · intro o
      change ok request (initial request) (plan 0 (initial request)) ∧ (_ ∨ _)
      constructor
      · norm_num [ok,request,plan,initial,route]
        exact ⟨[],by simp [travel]⟩
      · left
        norm_num [stopped,request,plan,initial]
    · rintro ⟨y, hy, hp, _⟩
      dsimp only [gold, WholeReference.model, model, submitted] at hp
      subst y
      first
      | have clash := congrArg (@Action.accept point) (hy.1 1 (initial request))
        simp [plan] at clash
      | have clash := congrArg (@Action.accept point) (hy.2 1 (initial request))
        simp [plan] at clash
      | have clash := congrArg (@Action.accept point) (hy 1 (initial request))
        simp [plan] at clash
  | exact .unknown
end
#print axioms finding
#reduce finding.status
"""
