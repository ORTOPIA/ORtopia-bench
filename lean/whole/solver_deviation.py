"""Check unilateral deviations expressed by replacing one decision row.

A competitor's other rows stay fixed. Shared variables are quantified
again in both formulations. Lean checks feasibility, the payoff comparison,
the joint graph and the objective direction for every admissible input.
"""
import re

from whole.solver_transfer import helpers


IMPORTS = ("Mathlib.Data.Real.Basic", "Mathlib.Algebra.BigOperators.Fin", "Mathlib.Tactic.Ring")


def applicable(reference, compiled):
    rows = compiled.get("feasible", "")
    return ("∑" in reference and "≠" in reference and "→" in reference
            and "∀" in rows and "∑" in rows and " - " in rows
            and re.search(r"\bthen\s+2\s+else\s+1\b", reference) is not None)


def source(reference, compiled):
    """Only unfold public names from the pinned model."""
    defs = ", ".join(("gold", "submitted", "WholeReference.model", *helpers(reference)))
    return _SOURCE.replace("@defs@", defs)


_SOURCE = """
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open scoped BigOperators

private theorem doubleTerm {J : Type} [DecidableEq J] (r j : J) (a b : ℝ) :
    (if r = j then (2 : ℝ) else 1)*a*b = a*b + (if r = j then a*b else 0) := by
  by_cases h : r = j <;> simp [h] <;> ring

-- Summing a doubled diagonal block is the same as adding that block
-- once more. No symmetry of the underlying coefficient array is required.
private theorem doubled {J H : Type} [Fintype J] [Fintype H] [DecidableEq J]
    (j : J) (a b : J → H → ℝ) :
    (∑ r, ∑ h, (if r = j then (2 : ℝ) else 1) * a r h * b r h)
       = (∑ r, ∑ h, a r h * b r h) + ∑ h, a j h * b j h := by
  simp only [doubleTerm, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Fintype.sum_ite_eq']

private theorem replaceRow {M G : Type} [Fintype M] [DecidableEq M]
    (a : M → G → ℝ) (i : M) (z : G → ℝ) (g : G) :
    (∑ k, (if k = i then z else a k) g) = z g + ((∑ k, a k g) - a i g) := by
  have aux : ∀ k, (if k = i then z else a k) g =
      a k g + (if k = i then z g - a k g else 0) := by
    intro k
    by_cases h : k = i <;> simp [h] <;> ring
  simp only [aux, Finset.sum_add_distrib, Fintype.sum_ite_eq']
  ring

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 1700000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · intro d hd x hx
      refine ⟨x, ?_, rfl, rfl⟩
      dsimp only [@defs@] at hx ⊢
      rcases x with ⟨a,b,c⟩
      simp only [doubled, ge_iff_le, forall_and, and_assoc] at hx ⊢
      obtain ⟨ha,hb,hc,hd',he,hopt⟩ := hx
      refine ⟨ha,hd',hb,hc,he,?_⟩
      intro i z u v h
      obtain ⟨hz,hu,hbal,hs,hprod⟩ := h
      -- Extend an alternative row and its shared response to a full plan.
      let w := fun k => if k = i then z else a k
      have nn : ∀ k g, 0 ≤ w k g := by
        intro k g
        dsimp only [w]
        split
        · exact hz g
        · exact ha k g
      have opt := hopt i ⟨w,u,v⟩
        ⟨nn, fun g => (replaceRow a i z g).trans (hbal g), hs, hu, hprod⟩
        (fun k hki g => by simp [w,hki])
      simpa only [w, if_pos rfl] using opt
    · intro d hd x hx
      refine ⟨x, ?_, rfl, rfl⟩
      dsimp only [@defs@] at hx ⊢
      rcases x with ⟨a,b,c⟩
      simp only [doubled, ge_iff_le, forall_and, and_assoc] at hx ⊢
      obtain ⟨ha,hd',hb,hc,he,hopt⟩ := hx
      refine ⟨ha,hb,hc,hd',he,?_⟩
      rintro i ⟨w,u,v⟩ ⟨hw,hbal,hs,hu,hprod⟩ frozen
      -- Conversely, the unchanged rows let us recover the reduced total.
      apply hopt i (w i) u v
      refine ⟨hw i,hu,?_,hs,hprod⟩
      intro g
      refine (replaceRow a i (w i) g).symm.trans (Eq.trans ?_ (hbal g))
      apply Finset.sum_congr rfl
      intro k _
      by_cases hki : k = i
      · simp [hki]
      · simpa only [if_neg hki] using frozen k hki g
  | exact .unknown
end
#print axioms finding
#reduce finding.status
"""
