"""Normalize rolling capacity rows and test strict count thresholds.

A decomposition of output into a baseline and increments may be used only
when proved from the source rows in each direction. A second, independent
route asks Lean for a separating plan at a fractional threshold.
"""
import re

from whole import solver_inputs, solver_transfer
from whole.open_helpers import TACTIC


IMPORTS = ("Mathlib.Data.Real.Basic", "Mathlib.Algebra.BigOperators.Fin", "Mathlib.Tactic.Linarith")
_PRIVATE = re.compile(r"^private def ([A-Za-z][A-Za-z0-9_]*)\s", re.M)
_BALANCE = re.compile(
    r"x\.([A-Za-z][A-Za-z0-9_]*) (\w+) (\w+)\s*=\s*d\.([A-Za-z][A-Za-z0-9_]*) \2"
    r"\s*\*\s*\w+ \(x\.([A-Za-z][A-Za-z0-9_]*) \2 \3\)\s*\+\s*(\w+) x \2 \3"
)


def _columns(reference):
    for output, _, _, lower, flag, total in _BALANCE.findall(reference):
        piece = re.search(r"\bdef " + re.escape(total) +
                          r" .*? := ∑ \w+, x\.([A-Za-z][A-Za-z0-9_]*)", reference)
        if piece:
            return output, lower, flag, piece[1]
    return None


def applicable(reference, compiled):
    rows = compiled.get("feasible", "")
    return "∑" in rows and " - " in rows and _columns(reference) is not None


def source(reference, compiled):
    """Insert identifiers only from the pinned model's declarations."""
    columns = _columns(reference)
    if columns is None:
        raise ValueError("missing baseline and increment columns")
    names = ", ".join(_PRIVATE.findall(reference))
    public = ", ".join(("gold", "submitted", "WholeReference.model", *solver_transfer.helpers(reference)))
    opening = f"        ortopia_open hx [{names}]\n" if names else ""
    code = _SOURCE.replace("@public@", public).replace("@opening@", opening)
    for key, name in zip(("out", "low", "flag", "seg"), columns):
        code = code.replace(f"@{key}@", name)
    return (TACTIC if names else "") + code


_SOURCE = """
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open scoped BigOperators

private theorem clippedIndex {n : ℕ} (t : Fin n) (d : ℕ) (p : Fin n → Prop) :
    (∀ i, i.val = t.val - d → p i) ↔ p ⟨t.val - d, lt_of_le_of_lt (Nat.sub_le ..) t.isLt⟩ := by
  refine ⟨fun h => h _ rfl, ?_⟩
  intro h i eq
  exact (Fin.ext eq : i = (⟨_, lt_of_le_of_lt (Nat.sub_le ..) t.isLt⟩ : Fin n)).symm ▸ h

private theorem firstIndex {n : ℕ} (p : Fin (n+1) → Prop) :
    (∀ i, i.val = 0 → p i) ↔ p 0 :=
  ⟨fun h => h _ rfl, fun h i hi => (Fin.ext hi : i = 0).symm ▸ h⟩

private theorem window (j t n : ℕ) :
    (t + 1 - n ≤ j ∧ j ≤ t) ↔ (j ≤ t ∧ t < j + n) := by omega

private theorem ramp (a b r : ℝ) : -r ≤ b - a ↔ a - r ≤ b := by
  constructor <;> intro h <;> linarith

private theorem aboveOne (a : ℕ) : 1 < a ↔ 2 ≤ a := by omega

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 2300000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    all_goals
      intro d hd x hx
      refine ⟨x, ?_, rfl, ?_⟩
      · dsimp only [@public@] at hx ⊢
@opening@        have eliminate : ∀ i t, WholeReference.Plan.@out@ x i t -
            WholeReference.Input.@low@ d i * (if WholeReference.Plan.@flag@ x i t then (1 : ℝ) else 0)
              = ∑ k, WholeReference.Plan.@seg@ x i t k := by
          have eq : ∀ i t, WholeReference.Plan.@out@ x i t =
              WholeReference.Input.@low@ d i * (if WholeReference.Plan.@flag@ x i t then (1 : ℝ) else 0) +
                ∑ k, WholeReference.Plan.@seg@ x i t k := by ortopia_from hx
          intro i t
          rw [eq]
          exact add_sub_cancel_left _ _
        simp only [eliminate, ge_iff_le, aboveOne, window, clippedIndex, firstIndex,
          ramp, sub_le_iff_le_add, add_comm, forall_and] at hx ⊢
        ortopia_from hx
      · rfl
  | exact .unknown
end
#print axioms finding
#reduce finding.status
"""


def _proposal(reference, compiled):
    """Pair small axes with an interior scalar from the admission search.

    Singleton index families often have size n+1. Setting n to zero exposes
    an off-by-one in a strict count bound when its right side is fractional.
    Admission and both attainability claims still require independent proofs.
    """
    rows = compiled.get("feasible", "")
    if compiled.get("observe") != "x" or not all(tok in rows for tok in ("∑", "if ", " < ")):
        return None
    if "Bool" not in reference or "∑" not in reference:
        return None
    fields = solver_inputs._fields(reference, "Parameter", "p")
    if not fields or any(f.args or f.result not in solver_inputs._NAT for f in fields):
        return None
    for _, data in solver_inputs.candidates(reference):
        if "(1 / 2)" in data:
            return "⟨" + ", ".join("0" for _ in fields) + "⟩", data
    return None


def witness_applicable(reference, compiled):
    return _proposal(reference, compiled) is not None


def trial(reference, compiled, index=0):
    proposal = _proposal(reference, compiled)
    if proposal is None or type(index) is not int or index < 0:
        raise ValueError("invalid count trial")
    param, data = proposal
    names = ", ".join(_PRIVATE.findall(reference))
    # Other trials in the same Lean file can already have loaded ortopia_open.
    preamble = TACTIC.replace("ortopia_open", "capacity_open").replace("OrtopiaOpen", "CapacityOpen")
    code = _TRIAL.replace("@param@", param).replace("@data@", data).replace("@id@", str(index))
    for local, indent in (("d", "    all_goals "), ("hy", "      ")):
        cmd = f"{indent}capacity_open {local} [{names}]\n" if names else ""
        code = code.replace(f"@open_{local}@", cmd)
    return (preamble if names else "") + code


_TRIAL = """
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
namespace Trial@id@
def sampleInput : Option (Sigma GInput) := by
  first
  | ortopia_try 60000 =>
    exact some ⟨(@param@ : GParam), @data@⟩
  | exact none
def admitted : Option (Σ p : GParam, {d : GInput p // (gold p).accepts d}) := by
  first
  | ortopia_try 420000 =>
    let p : GParam := @param@
    let d : GInput p := @data@
    refine some ⟨p, d, ?_⟩
    dsimp only [p, d, gold, WholeReference.model]
@open_d@    all_goals norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
  | exact none
def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 400000 =>
    apply Pilot.Finding.different
    intro h
    let z := admitted.get (by rfl)
    let p := z.1
    let d := z.2.val
    let x : (submitted p).Raw d := by
      constructor <;> intros <;> first | exact 0 | exact false
    refine PlanGraph.candOnly (a := gold p) (b := submitted p) d x z.2.property ?_ ?_ (h p)
    · dsimp only [x, d, p, z, admitted, sampleInput, Option.get, submitted]
      all_goals norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
    · rintro ⟨y, hy, hp, hv⟩
      dsimp only [gold, WholeReference.model, submitted] at hp
      subst y
      dsimp only [x, d, p, z, admitted, sampleInput, Option.get, gold, WholeReference.model] at hy
@open_hy@      norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.sum_univ_zero] at hy
  | exact .unknown
end Trial@id@
#print axioms Trial@id@.finding
#print axioms Trial@id@.admitted
#reduce Trial@id@.finding.status
#reduce Trial@id@.sampleInput.isSome
#reduce Trial@id@.admitted.isSome
"""
