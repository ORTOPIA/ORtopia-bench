"""Verify guarded Boolean assignment and pairwise ordering formulations.

Only the pinned reference proposes pairs of selection and eligibility
fields. In both directions Lean must derive the eligibility implication
from the source rows before any mask may be removed.
"""
import re

from whole.open_helpers import TACTIC
from whole.solver_transfer import helpers


IMPORTS = (
    "Mathlib.Data.Real.Basic",
    "Mathlib.Algebra.BigOperators.Fin",
    "Mathlib.Tactic.Linarith",
)
_PAIR = re.compile(
    r"([A-Za-z][A-Za-z0-9_]*) \(x\.([A-Za-z][A-Za-z0-9_]*) (\w+) (\w+)\)"
    r"\s*≤\s*\1 \(d\.([A-Za-z][A-Za-z0-9_]*) \3 \4\)"
)


def _pairs(reference):
    return tuple(dict.fromkeys((s, e) for _, s, _, _, e in _PAIR.findall(reference)))


def applicable(reference, compiled):
    return "if " in compiled.get("feasible", "") and "Bool" in reference and bool(_pairs(reference))


def source(reference, compiled):
    """Insert only reference projections and a fixed collection of tactics."""
    names = ", ".join(re.findall(r"^private def ([A-Za-z][A-Za-z0-9_]*)\s", reference, re.M))
    public = ", ".join(("gold", "submitted", "WholeReference.model", *helpers(reference)))
    opening = f"ortopia_open hx [{names}]" if names else "skip"
    facts = []
    rules = ["foldPair"]
    for j, (selected, eligible) in enumerate(_pairs(reference)):
        facts.append(f"        have h{j} : ∀ i a, WholeReference.Plan.{selected} x i a = true → "
                     f"WholeReference.Input.{eligible} d i a = true := by ortopia_from plain\n")
        rules.extend(f"{lemma} h{j}" for lemma in ("masked", "weightedMask", "guardRow", "guardSum", "ordering"))
    code = _SOURCE.replace("@defs@", public).replace("@open@", opening)
    code = code.replace("@intro@", "".join(facts)).replace("@rules@", ", ".join(rules))
    return (TACTIC if names else "") + code


_SOURCE = """
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open scoped BigOperators
private def bitV (b : Bool) : ℝ := if b then 1 else 0
private theorem toBitV (b : Bool) : (if b then (1 : ℝ) else 0) = bitV b := rfl
private theorem bitImplies (a b : Bool) :
    bitV a ≤ bitV b ↔ (a = true → b = true) := by cases a <;> cases b <;> simp [bitV]
private theorem bitNonneg (a : Bool) : 0 ≤ bitV a := by cases a <;> simp [bitV]

section
variable {I A : Type} {s e : I → A → Bool}
private theorem masked (h : ∀ i a, s i a = true → e i a = true) (i : I) (a : A) :
    (if e i a then bitV (s i a) else 0) = bitV (s i a) := by
  cases hs : s i a with
  | true => simp [h i a hs]
  | false => simp [bitV]
private theorem weightedMask (h : ∀ i a, s i a = true → e i a = true) (i : I) (a : A) (c : ℝ) :
    (if e i a then bitV (s i a) * c else 0) = bitV (s i a) * c := by
  cases hs : s i a with
  | true => simp [h i a hs]
  | false => simp [bitV]
private theorem guardRow (h : ∀ i a, s i a = true → e i a = true) (i : I) (a : A) (b : Bool) :
    (e i a = true → bitV (s i a) ≤ bitV b) ↔ bitV (s i a) ≤ bitV b := by
  simp only [bitImplies]
  exact ⟨fun H t => H (h i a t) t, fun H _ => H⟩
private theorem guardSum (h : ∀ i a, s i a = true → e i a = true) (i : I) (a : A) (b c : Bool) :
    (e i a = true → bitV (s i a) ≤ bitV b + bitV c) ↔ bitV (s i a) ≤ bitV b + bitV c := by
  refine ⟨fun H => ?_, fun H _ => H⟩
  by_cases t : s i a = true
  · exact H (h i a t)
  · simpa [bitV, t] using add_nonneg (bitNonneg b) (bitNonneg c)

-- The two directed indicators must sum to the conjunction of the two
-- selections. Either direction additionally implies its global order.
private def pairRow (u v a b g : Bool) : Prop :=
  bitV u ≤ bitV g ∧ bitV u + bitV v ≤ bitV a ∧ bitV u + bitV v ≤ bitV b ∧
  bitV a + bitV b - 1 ≤ bitV u + bitV v
private theorem pairActive {u v a b g : Bool} (h : pairRow u v a b g)
    (hu : u = true) : v = false ∧ a = true ∧ b = true := by
  obtain ⟨_,ha,hb,_⟩ := h
  subst u
  cases v <;> cases a <;> cases b <;> simp [bitV] at ha hb ⊢ <;> linarith

-- Apply the eligibility guard to distinct, eligible pairs only. Off the
-- guard, both directions must be false. On the diagonal this follows
-- even when the unguarded row itself holds, since the sum is doubled.
private theorem ordering (h : ∀ i a, s i a = true → e i a = true)
    (ord : I → I → A → Bool) (g : I → I → Bool) :
    (∀ i j a, pairRow (ord i j a) (ord j i a) (s i a) (s j a) (g i j)
       ∨ (i = j ∧ ord i j a = false)) ↔
    ((∀ i j a, ord i j a = true → (i ≠ j ∧ e i a = true) ∧ e j a = true) ∧
      ∀ i j a, ((i ≠ j ∧ e i a = true) ∧ e j a = true) →
        pairRow (ord i j a) (ord j i a) (s i a) (s j a) (g i j)) := by
  constructor
  · intro src
    constructor
    · intro i j a t
      rcases src i j a with hr|⟨_,hf⟩
      · obtain ⟨hv,ha,hb⟩ := pairActive hr t
        refine ⟨⟨?_,h i a ha⟩, h j a hb⟩
        intro same
        subst j
        simp [t] at hv
      · simp [t] at hf
    · rintro i j a ⟨⟨ne,_⟩,_⟩
      exact (src i j a).resolve_right (fun bad => ne bad.1)
  · rintro ⟨allowed, rows⟩ i j a
    by_cases same : i = j
    · right
      refine ⟨same, ?_⟩
      cases ho : ord i j a
      · rfl
      · exact False.elim ((allowed i j a ho).1.1 same)
    left
    by_cases valid : (i ≠ j ∧ e i a = true) ∧ e j a = true
    · exact rows i j a valid
    have no1 : ord i j a ≠ true := fun ho => valid (allowed i j a ho)
    have no2 : ord j i a ≠ true := fun ho => valid ⟨⟨same,(allowed j i a ho).2⟩,(allowed j i a ho).1.2⟩
    have no3 : ¬ (s i a = true ∧ s j a = true) := fun hs => valid ⟨⟨same,h i a hs.1⟩,h j a hs.2⟩
    cases hi : s i a <;> cases hj : s j a <;> simp [pairRow, bitV, no1, no2, hi, hj] at no3 ⊢
    all_goals exact bitNonneg (g i j)
end

private theorem foldPair (u v a b g : Bool) :
    (bitV u ≤ bitV g ∧ bitV u + bitV v ≤ bitV a ∧ bitV u + bitV v ≤ bitV b ∧
     bitV a + bitV b - 1 ≤ bitV u + bitV v) ↔ pairRow u v a b g := Iff.rfl

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 4000000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    all_goals
      intro d hd x hx
      refine ⟨x, ?_, rfl, ?_⟩
      · dsimp only [@defs@] at hx ⊢
        @open@
        simp only [toBitV, ge_iff_le] at hx ⊢
        have plain := hx
        try simp only [forall_and, bitImplies] at plain
@intro@        try simp only [@rules@] at hx ⊢
        try simp only [pairRow, forall_and, and_imp, bitImplies, Bool.not_eq_true,
          add_assoc, add_left_comm, add_comm, mul_comm] at hx ⊢
        all_goals ortopia_from hx
      · rfl
  | exact .unknown
end
#print axioms finding
#reduce finding.status
"""
