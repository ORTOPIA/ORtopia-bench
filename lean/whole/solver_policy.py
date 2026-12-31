"""Certify equivalent lexicographic choices among maximizing policies.

Assume an actual maximizer on each side by unpacking its own feasibility
predicate. A feasible competitor ties its score exactly when it maximizes
too. Apply the primary tie rule to its first coordinate and the secondary
rule only at a common first coordinate. No existence, uniqueness, or
concavity assumption is needed.
"""
import re

from whole import solver_transfer
from whole.open_helpers import TACTIC


IMPORTS = ("Mathlib.Data.Real.Basic", "Mathlib.Tactic.Ring")
_WRAPPER = re.compile(
    r"(?m)^(?:noncomputable )?def model\b[^\n]*?:=\s*"
    r"([A-Za-z][A-Za-z0-9_]*)\.model\b"
)
_PRIVATE = ("maximizing", "domain", "profit", "sales")


def applicable(reference, compiled):
    rows = compiled.get("feasible", "")
    if (compiled.get("raw_type") not in ("(GPlan p)", "(WholeReference.Plan p)")
            or compiled.get("observe") != "x" or rows.count("∀") < 5
            or rows.count(" = ") < 2 or rows.count(" → ") < 3):
        return False
    return bool(_WRAPPER.search(reference) or "maximizing" in reference)


def source(reference, compiled):
    if not applicable(reference, compiled):
        raise ValueError("missing policy comparison rows")
    # The selected model may hide the score and the quantifier over maximizers.
    # Use only names from the trusted wrapper or a fixed list of helpers.
    wrapper = _WRAPPER.search(reference)
    ns = wrapper[1] if wrapper else "WholeReference"
    defs = ["gold", "WholeReference.model", "submitted"]
    if wrapper:
        defs.append(ns + ".model")
    else:
        defs.extend(solver_transfer.helpers(reference))
    helpers = ", ".join(ns + "." + name for name in _PRIVATE)
    return TACTIC + _PROOF.replace("@defs@", ", ".join(defs)).replace("@helpers@", helpers)


_PROOF = """
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
private theorem reverseSpread (a b c d : ℝ) : a - (b-c)*d = a + (c-b)*d := by ring

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 1200000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    all_goals
      intro d hd x hx
      refine ⟨x, ?_, rfl, rfl⟩
      dsimp only [@defs@] at hx ⊢
      ortopia_open hx [@helpers@]
      simp only [ge_iff_le, reverseSpread, and_assoc] at hx ⊢
    · rcases hx with ⟨a,b,c,d',e,m,o⟩
      refine ⟨a,c,d',e,b,m, ?_,?_⟩
      · rintro u v ⟨l,h,n,t⟩
        refine (o u v ⟨l,h,n,?_⟩).1
        intro j k hj
        rw [t]
        exact m j k hj
      · rintro v ⟨n,t⟩
        refine (o _ v ⟨c,d',n,?_⟩).2 rfl
        intro j k hj
        rw [t]
        exact m j k hj
    · rcases hx with ⟨a,c,d',e,b,m,o,r⟩
      refine ⟨a,b,c,d',e,m,?_⟩
      rintro u v ⟨l,h,n,j⟩
      have t := le_antisymm (m u v ⟨l,h,n⟩) (j _ _ ⟨c,d',e⟩)
      refine ⟨o u v ⟨l,h,n,t⟩,?_⟩
      intro eu
      subst u
      exact r v ⟨n,t⟩
  | exact .unknown
end
#print axioms finding
#reduce finding.status
"""
