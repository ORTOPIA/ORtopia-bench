"""Bridge whole-number quotient indices and half-open blocks.

A range guard has a unique owning block when the denominator is positive.
Normalize masked sums and predecessor chains under that guard. The two
directional transfers share a single proof of feasibility and one of cost.
"""
import re

from whole.open_helpers import TACTIC
from whole.solver_transfer import helpers


IMPORTS = ("Mathlib.Data.Real.Sqrt", "Mathlib.Algebra.BigOperators.Fin")


def _divisors(reference):
    """Use only simple Nat projections of the reference parameter."""
    names = re.findall(r"\.val\s*/\s*p\.([a-zA-Z][a-zA-Z0-9_]*)\b", reference)
    return tuple(dict.fromkeys(n for n in names if re.search(rf"\b0\s*<\s*p\.{n}\b", reference)))


def applicable(reference, compiled):
    rows = compiled.get("feasible", "") + compiled.get("value", "")
    return (compiled.get("observe") == "x" and bool(_divisors(reference))
            and "Fin.val" in rows and "if " in rows and "∑" in rows)


def source(reference, compiled):
    names = re.findall(r"^private (?:noncomputable )?def ([A-Za-z][A-Za-z0-9_]*)\s", reference, re.M)
    opening = "ortopia_open pos0 [" + ", ".join(dict.fromkeys(names)) + "]" if names else "skip"
    defs = ", ".join(("gold", "submitted", "WholeReference.model", *helpers(reference)))
    proofs, rules = [], []
    for index, field in enumerate(_divisors(reference)):
        h = f"pos{index}"
        proofs.append(f"      have {h} : 0 < p.{field} := by ortopia_from hd")
        rules.extend((f"block _ {h}", f"onChainBlock _ {h}", f"tailBlock _ {h}",
                      f"Nat.le_div_iff_mul_le {h}"))
    if not proofs:
        raise ValueError("expected a positive reference divisor")
    body = _BODY.replace("@defs@", defs).replace("@open@", opening)
    body = body.replace("@positive@", "\n".join(proofs)).replace("@rules@", ", ".join(rules))
    return (TACTIC if names else "") + body


_BODY = """
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open scoped BigOperators

private theorem byRoot (z : ℝ) [Decidable (∃ x : ℝ, 0 ≤ x ∧ x*x = z)] :
    (if h : ∃ x : ℝ, 0 ≤ x ∧ x*x = z then Classical.choose h else 0) = Real.sqrt z := by
  split
  · rename_i h
    have hh := Classical.choose_spec h
    have hn : 0 ≤ z := by rw [← hh.2]; exact mul_self_nonneg _
    exact ((Real.sqrt_eq_iff_mul_self_eq hn hh.1).mpr hh.2).symm
  · rename_i h
    apply Eq.symm
    apply Real.sqrt_eq_zero_of_nonpos
    by_contra! hz
    exact h ⟨_, Real.sqrt_nonneg _, Real.mul_self_sqrt hz.le⟩

private theorem block (b : ℕ) (hb : 0 < b) (j r : ℕ) :
    j*b ≤ r ∧ r < (j+1)*b ↔ r/b = j := by
  rw [← Nat.le_div_iff_mul_le hb, ← Nat.div_lt_iff_lt_mul hb]
  omega

private theorem chain (b : ℕ) (hb : 0 < b) {n : ℕ} (r : Fin (n*b)) (f : ℕ → Prop) :
    (∃ i : Fin n, f i.val ∧ r.val/b = i.val) ↔ f (r.val/b) := by
  constructor
  · rintro ⟨i,h,e⟩
    rwa [e]
  · exact fun h => ⟨⟨_,(Nat.div_lt_iff_lt_mul hb).mpr r.isLt⟩, h, rfl⟩

private theorem onChainBlock (b : ℕ) (hb : 0 < b) {n : ℕ} (r : Fin (n*b)) (u i j : ℕ) :
    (∃ a : Fin n, (∃ k : ℕ, k ≤ i ∧ a.val+k*u=j) ∧ r.val/b = a.val) ↔ ∃ k : ℕ, k ≤ i ∧ r.val/b+k*u=j :=
  chain b hb r (fun a => ∃ k : ℕ, k ≤ i ∧ a+k*u=j)

private theorem tailBlock (b : ℕ) (hb : 0 < b) (j r : ℕ) :
    r/b = j ∧ r ≠ j*b ↔ r/b = j ∧ j*b < r := by
  have h := (block b hb j r).mpr
  constructor
  · rintro ⟨e,ne⟩
    exact ⟨e, lt_of_le_of_ne (h e).1 (Ne.symm ne)⟩
  · exact fun h => ⟨h.1,h.2.ne'⟩

-- Choosing a single Decidable instance removes differences between
-- computed and classical guards without assuming identical proof terms.
private noncomputable def ortopiaIf (q : Prop) (x y : ℝ) : ℝ :=
  @ite ℝ q (Classical.propDecidable q) x y

private theorem iteMask (q : Prop) [d : Decidable q] (x y : ℝ) :
    (if q then x else y) = ortopiaIf q x y := by
  unfold ortopiaIf
  exact congrArg (fun inst => @ite ℝ q inst x y) (Subsingleton.elim _ _)

private theorem realSwap (x y : ℝ) : x * y = y * x := mul_comm _ _

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 1600000 =>
    -- Rewrite the dependent choice before changing the predicates inside sums.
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
@positive@
      dsimp only [@defs@]
      @open@
      try simp only [↓byRoot, @rules@, and_imp, one_mul, neg_one_mul,
        Nat.cast_add, Nat.cast_one, add_assoc, iteMask]
      all_goals try simp only [realSwap]
      all_goals constructor <;> intro hx <;> ortopia_from hx
    · intro d hd x
@positive@
      dsimp only [@defs@]
      @open@
      try simp only [↓byRoot, @rules@, Nat.cast_add, Nat.cast_one, iteMask]
      all_goals rfl
  | exact .unknown
end
#print axioms finding
#reduce finding.status
"""
