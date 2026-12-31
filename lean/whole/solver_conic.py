"""Normalize conic epigraph records with finite sums and chosen roots."""
import re

from whole.open_helpers import TACTIC


IMPORTS = ("Mathlib.Data.Real.Sqrt", "Mathlib.Algebra.BigOperators.Fin")


def _symbols(reference):
    ns = re.search(r"Raw := fun _ => ([A-Za-z][A-Za-z0-9_]*)\.Choice\s", reference)
    root = re.search(r"private noncomputable def ([A-Za-z][A-Za-z0-9_]*) \(\w+ : ℝ\) : ℝ", reference)
    if ns and root and "Classical.choose" in reference and ns[1]+".reference " in reference:
        return ns[1], root[1]


def applicable(reference, compiled):
    return (compiled.get("observe") == "(Prod.fst x)" and "Real.sqrt" in compiled.get("feasible", "")
            and compiled.get("raw_type", "").count("×") == 5 and bool(_symbols(reference)))


def source(reference, compiled):
    namespace, root = _symbols(reference)
    body = _SOURCE.replace("@check@", _CHECK)
    return TACTIC + body.replace("@prefix@", namespace).replace("@root@", root)


_CHECK = """      all_goals
        simp only [gold, submitted, WholeReference.model, @prefix@.reference,
          @prefix@.referenceCost, @prefix@.dist2, @prefix@.sq] at hx ⊢
        ortopia_open hx [@root@]
        try simp only [scalarRoot] at hx ⊢
        simp only [totalFin, ← sq, div_one, quotient, forall_and, ge_iff_le] at hx ⊢
        try simp only [lengthSquare] at hx ⊢
        all_goals ortopia_from hx"""


_SOURCE = """
open scoped BigOperators
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

"""
SCALAR_ROOT = """private theorem scalarRoot (v : ℝ) [Decidable (∃ r : ℝ, 0 ≤ r ∧ r * r = v)] :
    (if h : ∃ r : ℝ, 0 ≤ r ∧ r * r = v then Classical.choose h else 0) = Real.sqrt v := by
  split
  next h =>
    obtain ⟨hn,hs⟩ := Classical.choose_spec h
    have hv : 0 ≤ v := hs ▸ mul_self_nonneg _
    exact ((Real.sqrt_eq_iff_mul_self_eq hv hn).mpr hs).symm
  next h =>
    have hn : v ≤ 0 := le_of_not_gt fun hv =>
      h ⟨_,Real.sqrt_nonneg _,Real.mul_self_sqrt hv.le⟩
    exact (Real.sqrt_eq_zero_of_nonpos hn).symm
"""
_SOURCE += SCALAR_ROOT + """
private theorem totalFin (n : ℕ) (f : Fin n → ℝ) :
    @prefix@.total n f = ∑ i, f i := by
  induction n with
  | zero => simp [@prefix@.total]
  | succ n ih =>
    rw [@prefix@.total, Fin.sum_univ_castSucc, ih]

private theorem lengthSquare (n : ℕ) (f : Fin n → ℝ) :
    Real.sqrt (∑ i, (f i)^2) ^ 2 = ∑ i, (f i)^2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem quotient (a b : ℝ) : (1/b)*a = a/b := by
  rw [one_div, mul_comm, div_eq_mul_inv]

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 970000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    all_goals intro d hd x hx
    · rcases x with ⟨a,b,l,v,e,k,w⟩
      refine ⟨((a,b),l,v,w,e,k), ?_, rfl, ?_⟩
@check@
    · rcases x with ⟨⟨a,b⟩,l,v,w,e,k⟩
      refine ⟨⟨a,b,l,v,e,k,w⟩, ?_, rfl, ?_⟩
@check@
  | exact .unknown
end
#print axioms finding
#reduce finding.status
"""
