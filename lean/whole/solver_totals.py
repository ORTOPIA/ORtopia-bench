"""Convert archived real totals, including nested groups and reordered sums.

Match the wrapper contract rather than a problem id. A theorem about an
archived cost expression serves only as an intermediate equality. Lean
must also check the submitted expression and every feasibility condition.
"""
import re


IMPORTS = ("Mathlib.Algebra.BigOperators.Fin",)


def _shape(reference):
    if "import ArchiveReference" not in reference:
        return None
    m = re.search(r"feasible := (\w+)\.Reference\b", reference)
    if m and f"value := {m[1]}.value" in reference and f"{m[1]}.Decision ℝ" in reference:
        return m[1], "mean"
    m = re.search(r"feasible := fun d x => (\w+)\.reference d x\.assignment x\.service x\.flow", reference)
    if m and f"{m[1]}.referenceCost d x.assignment x.service x.flow" in reference:
        return m[1], "permutation"
    return None


def applicable(reference, compiled):
    shape = _shape(reference)
    if not shape or compiled.get("observe") != "x" or "∑" not in compiled.get("value", ""):
        return False
    rows = compiled.get("feasible", "")
    return "∑" in rows and (".size" in rows if shape[1] == "mean" else ".flow" in rows)


def source(reference, compiled):
    ns, kind = _shape(reference)
    extras, proof = (_CARDINAL, _MEAN) if kind == "mean" else ("", _PERMUTATION)
    return (_TOTAL + extras + _START + proof + _FINISH).replace("@archive@", ns)


_TOTAL = """open scoped BigOperators

private theorem finiteTotal (n : Nat) (f : Fin n → ℝ) : Audit.total n f = ∑ i, f i := by
  induction n with
  | zero => simp [Audit.total]
  | succ n ih => rw [Audit.total, ih, Fin.sum_univ_castSucc]

"""

_CARDINAL = """private theorem toScalar (n : Nat) : (@archive@.scalar n : ℝ) = (n : ℝ) := by
  induction n with
  | zero => simp [@archive@.scalar]
  | succ n ih => simp [@archive@.scalar, ih]

private theorem reciprocal (x y : ℝ) : (1/y)*x = x/y := by
  rw [one_div, div_eq_mul_inv, mul_comm]

"""

_START = """def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 1500000 =>
    apply Pilot.Finding.equivalent
    intro p
    refine (fun (rows : ∀ d (x : GPlan p), (gold p).feasible d x ↔ (submitted p).feasible d x)
        (same : ∀ d (x : GPlan p), (gold p).value d x = (submitted p).value d x) => ?_) ?rows ?cost
    case cost =>
      intro d x
"""

_MEAN = """      simp only [gold, WholeReference.model, submitted, @archive@.value, finiteTotal]
    case rows =>
      intro d x
      simp only [gold, WholeReference.model, submitted, @archive@.Reference,
        @archive@.resource, @archive@.effect, @archive@.contact, finiteTotal, toScalar, reciprocal]
      constructor
      · rintro ⟨c,r,pair,q,b,z⟩
        exact ⟨fun i a => (z i a).1,fun i a => (z i a).2,
          fun g a => (c g a).1,fun g a => (c g a).2,fun g => (r g).1,fun g => (r g).2,
          fun g h ne a => pair a g h ne,q,b⟩
      · rintro ⟨l,u,lo,hi,a,b,pair,q,z⟩
        exact ⟨fun g i => ⟨lo g i,hi g i⟩,fun g => ⟨a g,b g⟩,
          fun i g h ne => pair g h ne i,q,z,fun i j => ⟨l i j,u i j⟩⟩
"""

_PERMUTATION = """      dsimp only [gold, WholeReference.model, submitted]
      rw [← @archive@.min_cost_preserved _ _ _ _ (show Audit.SumLaws ℝ from
        ⟨zero_add, add_zero, add_assoc, add_comm⟩)]
      simp only [@archive@.candidateCost, @archive@.baseCost, finiteTotal, Audit.bit, mul_assoc, add_assoc]
    case rows =>
      intro d x
      simp only [gold, WholeReference.model, submitted, @archive@.reference, finiteTotal, Audit.bit]
"""

_FINISH = """    apply PlanGraph.equivalentOfTransfers
    · rfl
    · exact fun d _ x hx => ⟨x,(rows d x).mp hx,rfl,(same d x).symm⟩
    · exact fun d _ x hx => ⟨x,(rows d x).mpr hx,rfl,same d x⟩
  | exact .unknown
#print axioms finding
#reduce finding.status
"""
