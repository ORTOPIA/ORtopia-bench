"""Eliminate a private max-plus recursion in finite-horizon objectives.

The closed form takes the supremum of release times plus every subsequent
duration. The Lean proof constructs the trace and proves its value for *every*
feasible trace, including when release times are negative.
"""
import re
from string import Template

from whole import solver_inputs


IMPORTS = ("Mathlib.Algebra.BigOperators.Fin", "Mathlib.Data.Real.Archimedean")


def _axes(reference):
    """Only simple field names from the pinned reference may enter tactics."""
    plans = solver_inputs._fields(reference, "Plan", "x")
    inputs = solver_inputs._fields(reference, "Input", "d")
    for plan in plans:
        if len(plan.args) != 1 or plan.result not in ("Int", "ℤ"):
            continue
        for data in inputs:
            if len(data.args) != 2 or data.args[1] != plan.args[0] or data.result not in ("Nat", "ℕ"):
                continue
            names = (plan.name[2:], data.name[2:], *(a.removeprefix("Fin p.") for a in data.args))
            if (all(a.startswith("Fin p.") for a in data.args)
                    and all(re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", s) for s in names)):
                return names
    return None


def applicable(reference, compiled):
    return (compiled.get("observe") == "(Prod.fst x)" and "sSup" in reference
            and "max " in compiled.get("feasible", "") and _axes(reference) is not None)


def source(reference, compiled):
    axes = _axes(reference)
    if not axes:
        raise ValueError("no finite release and duration axes")
    return _PROOF.substitute(dict(zip(("release", "duration", "sample", "period"), axes)))


_PROOF = Template("""open scoped BigOperators
namespace PrefixProof
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
variable {n : ℕ} (r : Fin n → ℤ) (d : Fin n → ℕ)
def state : (j : ℕ) → j < n → ℤ
  | 0, h => d ⟨0, h⟩
  | j+1, h => max (r ⟨j, by omega⟩) (state j (by omega)) + d ⟨j+1,h⟩

def term (k j : Fin n) : ℝ :=
  (∑ i : Fin n, if i.val + 1 = k.val then (r i : ℝ) else 0) +
  (∑ i : Fin n, if k ≤ i ∧ i ≤ j then (d i : ℝ) else 0)

theorem diag (j : Fin n) :
    (∑ i : Fin n, if j ≤ i ∧ i ≤ j then (d i : ℝ) else 0) = (d j : ℝ) := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    exact if_neg (by omega)
  · simp

theorem firstTerm (j : Fin n) (hj : j.val = 0) : term r d j j = d j := by
  simp [term, diag, hj]

theorem nextTerm (j k : Fin n) (h : j.val + 1 = k.val) :
    term r d k k = (r j : ℝ) + d k := by
  unfold term
  rw [diag, Finset.sum_eq_single j]
  · simp [h]
  · intro i _ hi
    exact if_neg (by omega)
  · simp

theorem extendTerm (j k : Fin n) (h : j.val + 1 = k.val) (l : Fin n) (hl : l ≤ k) :
    term r d l k = term r d l j + d k := by
  unfold term
  rw [add_assoc]
  congr 1
  have single : (∑ i : Fin n, if i = k then (d i : ℝ) else 0) = d k := by simp
  rw [← single, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> first | omega | simp

-- Keep an attaining index together with upper bounds, so no real
-- supremum is exchanged with a limit or with a sum.
theorem closedForm (y : Fin n → ℤ)
    (base : ∀ j : Fin n, j.val = 0 → y j = d j)
    (step : ∀ j k : Fin n, j.val + 1 = k.val → y k = max (r j) (y j) + d k)
    (j : Fin n) :
    sSup (Set.range (fun k : Fin n => if k ≤ j then term r d k j else 0)) = (y j : ℝ) := by
  have cert (t : ℕ) (ht : t < n) :
      0 ≤ (y ⟨t, ht⟩ : ℝ) ∧
      (∀ i : Fin n, i ≤ ⟨t,ht⟩ → term r d i ⟨t,ht⟩ ≤ (y ⟨t,ht⟩ : ℝ)) ∧
      ∃ i : Fin n, i ≤ ⟨t,ht⟩ ∧ term r d i ⟨t,ht⟩ = (y ⟨t,ht⟩ : ℝ) := by
    induction t with
    | zero =>
      let a : Fin n := ⟨0,ht⟩
      rw [base a rfl, Int.cast_natCast]
      refine ⟨Nat.cast_nonneg _, ?_, a, le_refl _, firstTerm r d a rfl⟩
      intro i hi
      change i.val ≤ 0 at hi
      have he : i = a := Fin.ext (Nat.eq_zero_of_le_zero hi)
      subst i
      exact le_of_eq (firstTerm r d a rfl)
    | succ t ih =>
      let a : Fin n := ⟨t,by omega⟩
      let b : Fin n := ⟨t+1,ht⟩
      obtain ⟨pos, upper, i, hi, eq⟩ := ih (by omega)
      have hab : a.val + 1 = b.val := rfl
      change i ≤ a at hi
      have hib : i ≤ b := by omega
      rw [step a b rfl, Int.cast_add, Int.cast_max, Int.cast_natCast]
      refine ⟨add_nonneg (le_trans pos (le_max_right _ _)) (Nat.cast_nonneg _), ?_, ?_⟩
      · intro k hk
        change k ≤ b at hk
        by_cases e : k = b
        · subst k
          rw [nextTerm r d a b rfl]
          exact add_le_add_right (le_max_left _ _) _
        rw [extendTerm r d a b rfl k hk]
        exact add_le_add_right (le_trans (upper k (show k ≤ a by omega)) (le_max_right _ _)) _
      · rcases le_total (r a : ℝ) (y a : ℝ) with hr | hr
        · refine ⟨i, hib, ?_⟩
          rw [extendTerm r d a b rfl i hib, eq, max_eq_right hr]
        · refine ⟨b, le_refl _, ?_⟩
          rw [nextTerm r d a b rfl, max_eq_left hr]
  obtain ⟨pos, upper, i, hi, eq⟩ := cert j.val j.isLt
  apply le_antisymm
  · refine csSup_le ?_ ?_
    · exact ⟨_, j, rfl⟩
    rintro _ ⟨k, rfl⟩
    dsimp only
    split
    · exact upper k (by assumption)
    · exact pos
  · refine le_csSup (Set.finite_range _).bddAbove ?_
    exact ⟨i, (if_pos hi).trans eq⟩

theorem stateBase (a : Fin n) (h : a.val = 0) :
    state r d a.val a.isLt = d a := by
  rcases a with ⟨i,hi⟩
  dsimp at h
  subst i
  rfl

theorem stateStep (a : Fin n) (h : a.val + 1 < n) :
    state r d (a.val + 1) h = max (r a) (state r d a.val a.isLt) + d ⟨a.val + 1, h⟩ := by
  rfl

end PrefixProof
open PrefixProof
set_option linter.unreachableTactic false

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 300000 =>
    refine (fun (cost : ∀ (p : GParam) (d : GInput p) (x : GPlan p)
        (y : Fin p.$sample → Fin p.$period → ℤ)
        (_h : (submitted p).feasible d (x,y)),
        (gold p).value d x = (submitted p).value d (x,y)) => ?_) ?_
    swap
    · intro p d x y h
      dsimp only [gold, WholeReference.model, submitted] at h ⊢
      congr 1
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro j _
      have step (a b : Fin p.$period) (hab : a.val + 1 = b.val) :
          y s b = max (x.$release a) (y s a) + (d.${duration} s b : ℤ) := by
        have ha : a.val + 1 < p.$period := hab.symm ▸ b.isLt
        have he := h.2 s a ha
        simp only [dif_pos ha] at he
        have e : (⟨a.val+1,ha⟩ : Fin p.$period) = b := Fin.ext hab
        rw [e] at he
        exact he
      have value := closedForm x.$release (d.${duration} s) (y s) (h.1 s) step j
      unfold term at value
      rw [value]
      all_goals solve | simp only [neg_sub, add_comm, max_comm]
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · intro d hd x hx
      let y := fun (s : Fin p.$sample) (j : Fin p.$period) =>
        state (WholeReference.Plan.$release x) (d.${duration} s) j.val j.isLt
      have h : (submitted p).feasible d (x,y) := by
        dsimp only [submitted, y]
        constructor
        · intro s a ha
          exact stateBase _ _ a ha
        · intro s a ha
          simp only [dif_pos ha]
          exact stateStep _ _ a ha
      exact ⟨(x,y), h, rfl, (cost p d x y h).symm⟩
    · intro d hd z hz
      exact ⟨z.1, trivial, rfl, cost p d z.1 z.2 hz⟩
  | exact .unknown
end
#print axioms finding
#reduce finding.status
""")
