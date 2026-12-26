"""Instantiate abstract scalar and summation laws on the actual real domain."""

from pathlib import Path
from whole import formula19

dims = {
    "P0007": "cargo path arc",
    "P0046": "flight plane path maintenance requirement resource",
    "P0060": "n s k",
    "P0099": "n f k",
    "P0198": "vertex club",
    "P0411": "order path leg",
    "P0427": "batch sample representative coordinate",
    "P0432": "n b s",
}


def proof(pid):
    args = dims[pid]
    fields = ", ".join(args.split())
    mk = "numbers R, " + fields
    if pid == "P0411":
        mk = (
            "⟨R,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance⟩, "
            + fields
        )
    if pid == "P0099":
        mk += ", fun _ _ => sub_nonpos, fun _ _ => sub_nonneg"
    return (
        Path(__file__).with_name("RealNumbers.lean").read_text(encoding="utf8")
        + f"""
open Contract
abbrev parameter (R : Type) [LinearOrderedCommRing R] ({args} : Nat) : Parameter :=
  ⟨{mk}⟩

theorem ordered (R : Type) [LinearOrderedCommRing R] ({args} : Nat) :
    let p := parameter R {args}
    PlanGraph.Equivalent (asModel p (Reference.model p)) (asModel p (Candidate.model p)) := by
  exact (onUsualArithmetic.proved rfl) (parameter R {args}) {''.join('(law_'+k+' R) ' for k in formula19.law_names(pid))}

theorem effective ({args} : Nat) :
    let p := parameter ℝ {args}
    PlanGraph.Equivalent (asModel p (Reference.model p)) (asModel p (Candidate.model p)) :=
  ordered ℝ {args}

#print axioms sum_standard
#print axioms ordered
#print axioms effective
#check effective
"""
    )
