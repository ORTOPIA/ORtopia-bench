"""Check auxiliary representations of projected plans.

A record with two pairs of auxiliary columns can be packed into two tuples.
Adjacent inequalities on a finite sequence imply all ordered comparisons.

At zero dimensions a public decision may still exist. A single function
from Nat into Fin 0 rules out *every* submitted lift. This is a search hint
until Lean proves the original admission predicate and reference feasibility.
"""
import re

from whole import solver_inputs, solver_transfer, solver_witness


IMPORTS = solver_witness.IMPORTS


def applicable(reference, compiled):
    raw = compiled.get("raw_type", "")
    if compiled.get("observe") != "(Prod.fst x)" or "×" not in raw:
        return False
    params = solver_inputs._fields(reference, "Parameter", "p")
    if not params or any(f.args or f.result not in solver_inputs._NAT for f in params):
        return False
    return bool(re.search(r"\b(?:Nat|ℕ)\s*\)*\s*→\s*\(*Fin\s+\(*WholeReference\.Parameter\.", raw))


def trial(reference, compiled, index=0):
    if not applicable(reference, compiled) or type(index) is not int or index < 0:
        raise ValueError("invalid empty auxiliary trial")
    defs = ", ".join(("gold", "submitted", "WholeReference.model",
                      *solver_transfer.helpers(reference), solver_witness._FINITE))
    # Try only projections of right-nested pairs. No formula or identifier
    # from the submission enters the generated proof.
    depth = min(12, compiled["raw_type"].count("×"))
    probes = "\n".join(
        f"      | exact Fin.elim0 (y{'.2' * i}{suffix} 0)"
        for i in range(1, depth + 1) for suffix in (".1", ""))
    return f"""namespace Trial{index}
def sampleInput : Option (Sigma GInput) := by
  first
  | ortopia_try 60000 =>
    let p : GParam := by constructor <;> exact 0
    let d : GInput p := by
      constructor <;> first | exact fun i => Fin.elim0 i | exact (1:ℝ) | exact (1:Nat)
    exact some ⟨p,d⟩
  | exact none
def admitted : Option (Σ p : GParam, {{d : GInput p // (gold p).accepts d}}) := by
  first
  | ortopia_try 120000 =>
    let z := sampleInput.get (by rfl)
    refine some ⟨z.1, z.2, ?_⟩
    dsimp only [gold, WholeReference.model, z, sampleInput, Option.get]
    all_goals norm_num [{defs}]
  | exact none
def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 200000 =>
    apply Pilot.Finding.different
    intro h
    let z := admitted.get (by rfl)
    let p := z.1
    let d := z.2.val
    let x : (gold p).Raw d := by
      first
      | exact fun i => Fin.elim0 i
      | constructor <;> exact fun i => Fin.elim0 i
    refine PlanGraph.refOnly (a := gold p) (b := submitted p) d x z.2.property ?_ ?_ (h p)
    · dsimp only [gold, WholeReference.model, x, d, p, z, admitted, sampleInput, Option.get]
      all_goals norm_num [{defs}]
    · rintro ⟨y, hy, hp, hv⟩
      first
{probes}
  | exact .unknown
end Trial{index}
#print axioms Trial{index}.finding
#print axioms Trial{index}.admitted
#reduce Trial{index}.finding.status
#reduce Trial{index}.sampleInput.isSome
#reduce Trial{index}.admitted.isSome
"""


def equivalence_applicable(reference, compiled):
    """Recognize pairs of auxiliary columns and adjacent ordered indices."""
    return (compiled.get("observe") == "(Prod.fst x)"
            and compiled.get("raw_type", "").count("×") == 4
            and "Fin.castSucc" in compiled.get("feasible", "")
            and "extends Plan p" in reference)


def source(reference, compiled):
    normalize = ", ".join(("gold", "submitted", "WholeReference.model",
                          *solver_transfer.helpers(reference), "Finset.sum_ite_eq",
                          "mul_ite", "mul_zero", "mul_one", "Finset.mem_univ", "if_true",
                          "ge_iff_le", "Nat.zero_le", "true_and", "and_true", "Fin.isLt",
                          "and_self", "orderedRows", "implies_true"))
    return f"""set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
private theorem orderedRows {{n : Nat}} {{α : Type}} [Preorder α] (f : Fin (n+1) → α) :
    (∀ i j, i ≤ j → f i ≤ f j) ↔ (∀ i : Fin n, f i.castSucc ≤ f i.succ) := by
  constructor
  · intro h
    exact Fin.monotone_iff_le_succ.mp (fun {{i j}} hij => h i j hij)
  · intro h i j hij
    exact Fin.monotone_iff_le_succ.mpr h hij
def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 350000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · intro d hd x hx
      rcases x with ⟨a,b,c,e,f⟩
      refine ⟨(a,(b,c),e,f),?_,rfl,rfl⟩
      simp only [{normalize}] at hx ⊢
      ortopia_from hx
    · intro d hd x hx
      rcases x with ⟨a,⟨b,c⟩,e,f⟩
      refine ⟨⟨a,b,c,e,f⟩,?_,rfl,rfl⟩
      simp only [{normalize}] at hx ⊢
      ortopia_from hx
  | exact .unknown
end
#print axioms finding
#reduce finding.status
"""
