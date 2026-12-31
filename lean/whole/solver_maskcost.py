"""Transfer budgets after proving the disabled plan coordinates are zero.

The mask and decision names are taken only from reference implications.
The code must derive the implication separately in each direction.
"""
import re

from whole.solver_transfer import helpers


IMPORTS = ("Mathlib.Data.Real.Basic", "Mathlib.Algebra.BigOperators.Fin")
_MASK = re.compile(
    r"d\.([a-zA-Z][a-zA-Z0-9_]*)\s+(\w+)\s*\)*\s*=\s*false\s*\)*\s*→\s*"
    r"\(*x\.([a-zA-Z][a-zA-Z0-9_]*)\s+\2\s*\)*\s*=\s*\(*0\b"
)


def _fields(reference):
    return tuple(dict.fromkeys((a, b) for a, _, b in _MASK.findall(reference)))


def applicable(reference, compiled):
    feasible = compiled.get("feasible", "")
    return "∑" in feasible and "false" in feasible and "if " in reference and bool(_fields(reference))


def source(reference, compiled):
    facts, rules = [], []
    for j, (a, b) in enumerate(_fields(reference)):
        facts.append(f"        have z{j} : ∀ i, WholeReference.Input.{a} d i = false → "
                     f"WholeReference.Plan.{b} x i = (0 : ℝ) := by ortopia_from plain\n")
        rules.extend(f"{lemma} z{j}" for lemma in ("unmaskCost", "unmaskProduct", "binaryOn"))
    defs = ", ".join(("gold", "submitted", "WholeReference.model", *helpers(reference)))
    return (_SOURCE.replace("@defs@", defs).replace("@facts@", "".join(facts))
            .replace("@rules@", ", ".join(rules)))


_SOURCE = """
open scoped BigOperators
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
section
variable {I : Type} {a : I → Bool} {f : I → ℝ}

private theorem unmaskCost (h : ∀ i, a i = false → f i = 0) (i : I) (c : ℝ) :
    (if a i then c * f i else 0) = c * f i := by
  cases b : a i with
  | true => simp
  | false => simp [h i b]

private theorem unmaskProduct (h : ∀ i, a i = false → f i = 0) (i : I) (c : ℝ) :
    (if a i then f i * c else 0) = f i * c := by
  cases b : a i with
  | true => simp
  | false => simp [h i b]

private theorem binaryOn (h : ∀ i, a i = false → f i = 0) (i : I) :
    (a i = true → (f i = 0 ∨ f i = 1)) ↔ (f i = 0 ∨ f i = 1) := by
  refine ⟨fun hb => ?_, fun hb _ => hb⟩
  cases b : a i with
  | true => exact hb b
  | false => exact Or.inl (h i b)
end

private theorem splitLink (p q r s : Prop) :
    (p ∧ (q ∨ r) → s) ↔ (p → q → s) ∧ (p → r → s) := by
  constructor
  · intro h
    exact ⟨fun u v => h ⟨u, Or.inl v⟩, fun u v => h ⟨u, Or.inr v⟩⟩
  · rintro ⟨l,r⟩ ⟨hp,hq|hr⟩
    · exact l hp hq
    · exact r hp hr

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 950000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    all_goals
      intro d hd x hx
      refine ⟨x, ?_, rfl, ?_⟩
      · simp only [@defs@, forall_and] at hx ⊢
        have plain := hx
@facts@        simp only [@rules@, splitLink, forall_and, imp_and, ge_iff_le] at hx ⊢
        repeat' apply And.intro
        all_goals ortopia_from hx
      · rfl
  | exact .unknown
end
#print axioms finding
#reduce finding.status
"""
