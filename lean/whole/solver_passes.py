"""Normalize inventory recurrences and visit counts in finite routing models."""
import re
from itertools import combinations

from whole.open_helpers import TACTIC
from whole.solver_transfer import helpers


IMPORTS = ("Mathlib.Data.Real.Basic", "Mathlib.Algebra.BigOperators.Fin")


def applicable(reference, compiled):
    rows = compiled.get("feasible", "")
    return (compiled.get("observe") == "x" and "Finset.card" in rows and "∑" in rows
            and "Nat" in rows and "Fin.val" in rows and "Finset" in reference and "∑" in reference)


def source(reference, compiled):
    names = re.findall(r"^private (?:noncomputable )?def ([A-Za-z][A-Za-z0-9_]*)\s", reference, re.M)
    opening = "ortopia_open hd [" + ", ".join(names) + "]" if names else "skip"
    defs = ", ".join(("gold", "submitted", "WholeReference.model", *helpers(reference)))
    # Each distinct pair swaps in only one direction. Applying sum_comm
    # indiscriminately would allow the same two sums to swap forever.
    indices = re.findall(r"^abbrev ([A-Za-z][A-Za-z0-9_]*) \(p : Parameter\) := ((?:Fin |\{).+)$",
                         reference, re.M)
    axes = {}
    for name, body in indices:
        axes.setdefault("".join(body.split()), name)
    swaps = []
    for a, b in combinations(axes.values(), 2):
        swaps.append(f"swapDims (A := WholeReference.{a} p) (B := WholeReference.{b} p)")
    rules = ", ".join(("Finset.sum_add_distrib", *swaps))
    return ((TACTIC if names else "") + _BODY.replace("@defs@", defs)
            .replace("@open@", opening).replace("@swaps@", rules))


_BODY = """
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open scoped BigOperators

private theorem swapDims {A B : Type} [Fintype A] [Fintype B] (f : A → B → ℝ) :
    (∑ a, ∑ b, f a b) = ∑ b, ∑ a, f a b := Finset.sum_comm

private theorem oldEntry {n : ℕ} (t : Fin n) (f : Fin n → ℝ) :
    (∑ u : Fin n, if u.val + 1 = t.val then f u else 0) =
    if t.val = 0 then 0 else f ⟨t.val-1, lt_of_le_of_lt (Nat.sub_le ..) t.isLt⟩ := by
  by_cases ht : t.val = 0
  · simp [ht]
  · rw [if_neg ht]
    let v : Fin n := ⟨t.val-1, lt_of_le_of_lt (Nat.sub_le ..) t.isLt⟩
    have h : ∀ u : Fin n, (u.val + 1 = t.val) ↔ u = v := by
      intro u
      rw [Fin.ext_iff]
      dsimp [v]
      omega
    simp only [h, Fintype.sum_ite_eq']

private theorem withoutZero {n : ℕ} (s : Finset (Fin (n+1))) :
    (∀ i ∈ s, 0 < i.val) ↔ 0 ∉ s := by
  constructor
  · exact fun h hs => Nat.lt_irrefl 0 (h 0 hs)
  · intro h i hi
    by_contra! hn
    have : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero hn)
    exact h (this ▸ hi)

private theorem posIndex {n : ℕ} (i : Fin (n+1)) : 0 < i.val ↔ i ≠ 0 := by
  simp only [Ne, Fin.ext_iff, Fin.val_zero]
  omega

private theorem idxZero {n : ℕ} (i : Fin (n+1)) : i.val = 0 ↔ i = 0 := by
  simp only [Fin.ext_iff, Fin.val_zero]

private theorem dropIte (q : Prop) [Decidable q] (a b c : ℝ) :
    (if q then a else if q then b else c) = (if q then a else c) := by
  by_cases h : q <;> simp [h]

private theorem passImplies (a b : Bool) :
    ((if a then (1 : ℝ) else 0) ≤ (if b then (1 : ℝ) else 0)) ↔ (a = true → b = true) := by
  cases a <;> cases b <;> simp

private theorem intIte (q : Prop) [Decidable q] (a b : ℤ) :
    ((if q then a else b : ℤ) : ℝ) = if q then (a : ℝ) else (b : ℝ) := by split <;> rfl

private theorem pullGuard {I : Type} [Fintype I] (q : Prop) [Decidable q] (f : I → ℝ) :
    (if q then ∑ i, f i else 0) = ∑ i, if q then f i else 0 := by
  by_cases h : q <;> simp [h]

private theorem postponeGuard {P : Prop} {I : Type} {Q : I → Prop} :
    (P → ∀ i, Q i) ↔ (∀ i, P → Q i) :=
  ⟨fun h i p => h p i, fun h p i => h i p⟩

private theorem zeroGuard {n : ℕ} {P Q : Prop} (s : Finset (Fin (n+1))) :
    (P → 0 ∉ s → Q) ↔ (0 ∉ s → P → Q) :=
  ⟨fun h z p => h p z, fun h p z => h z p⟩

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 1700000 =>
    apply Pilot.Finding.equivalent
    intro p
    suffices cert :
        (∀ d : GInput p, (gold p).accepts d → ∀ x : GPlan p,
          (gold p).feasible d x ↔ (submitted p).feasible d x) ∧
        (∀ d : GInput p, (gold p).accepts d → ∀ x : GPlan p,
          (gold p).value d x = (submitted p).value d x) by
      apply PlanGraph.equivalentOfTransfers
      · rfl
      · intro d hd x hx
        exact ⟨x, (cert.1 d hd x).mp hx, rfl, (cert.2 d hd x).symm⟩
      · intro d hd x hx
        exact ⟨x, (cert.1 d hd x).mpr hx, rfl, cert.2 d hd x⟩
    constructor
    · intro d hd x
      dsimp only [@defs@]
      @open@
      try simp only [forall_and, gt_iff_lt, ge_iff_le, and_imp, oldEntry, dropIte,
        ↓withoutZero, posIndex, idxZero, Fin.le_def, pullGuard]
      try simp only [← Int.cast_le (R := ℝ), ← Nat.cast_le (α := ℝ), ← Nat.cast_inj (R := ℝ),
        Nat.cast_sum, Nat.cast_one, Nat.cast_zero, Nat.cast_add, Nat.cast_mul,
        Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ite, Int.cast_sum, Int.cast_sub,
        intIte, Int.cast_one, Int.cast_zero, Int.cast_natCast, passImplies]
      try simp only [postponeGuard, @swaps@]
      try simp only [zeroGuard]
      all_goals constructor <;> intro hx <;> ortopia_from hx
    · intro d hd x
      dsimp only [@defs@]
      @open@
      try simp only [Finset.mul_sum]
      try simp only [@swaps@]
      all_goals rfl
  | exact .unknown
end
#print axioms finding
#reduce finding.status
"""
