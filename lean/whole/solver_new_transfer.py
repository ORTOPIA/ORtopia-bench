"""Identity transfers for Boolean assignments with natural or real counts.

The selector only chooses an attempted proof. The plan, both sets of rows
and the two objectives below refer to the current elaborated models.
"""


IMPORTS = (
    "Mathlib.Data.Real.Basic",
    "Mathlib.Algebra.BigOperators.Fin",
    "Mathlib.Algebra.Order.BigOperators.Group.Finset",
)


def applicable(reference, compiled):
    rows = compiled.get("feasible", "")
    return (compiled.get("raw_type") in ("(GPlan p)", "(WholeReference.Plan p)")
            and compiled.get("observe") == "x"
            and all(token in reference for token in
                    ("def bit ", "def served ", "→ Bool", "∑", "≤ 1"))
            and rows.count("∑") >= 2 and "if " in rows and "Nat" in rows)


def source(reference, compiled):
    # No text from either expression is interpolated into the tactics.
    return _SOURCE


_SOURCE = r"""
open scoped BigOperators

private theorem castAssignmentBit (b : Bool) :
    ((↑(if b = true then 1 else 0 : ℕ)) : ℝ) = WholeReference.bit b := by
  cases b <;> simp [WholeReference.bit]

-- No positivity assumption on the cardinality of either side.
private theorem assignmentBound {n : ℕ} (f : Fin n → Bool) :
    (∑ i, if f i = true then (1 : ℕ) else 0) ≤ 1 ↔
    (∑ i, WholeReference.bit (f i)) ≤ 1 := by
  rw [← Nat.cast_le (α := ℝ)]
  simp only [Nat.cast_sum, Nat.cast_one, castAssignmentBit]

private theorem assignmentRange (b : Bool) :
    (if b = true then (1 : ℕ) else 0) ≤ 1 := by
  cases b <;> simp

private theorem assignmentBinary (b : Bool) : b = false ∨ b = true := by
  cases b <;> simp

private theorem assignmentValue (p : GParam) (d : GInput p) (x : GPlan p) :
    (gold p).value d x = (submitted p).value d x := by
  dsimp only [gold, WholeReference.model, WholeReference.served, submitted]
  solve
  | rfl
  | rw [Finset.sum_comm]
  | simp only [WholeReference.bit, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Finset.sum_comm]

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  apply Pilot.Finding.equivalent
  intro p
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d _ x hx
    refine ⟨x, ?_, rfl, (assignmentValue p d x).symm⟩
    have row := fun i => (assignmentBound (fun j => x i j)).mpr (hx.1 i)
    have col := fun j => (assignmentBound (fun i => x i j)).mpr (hx.2 j)
    -- Extra bounds and Boolean range rows are proved, not discarded.
    dsimp only [submitted]
    repeat' apply And.intro
    all_goals first
      | exact row
      | exact col
      | exact fun i j => assignmentRange (x i j)
      | exact fun i j => assignmentBinary (x i j)
  · intro d _ x hx
    refine ⟨x, ?_, rfl, assignmentValue p d x⟩
    dsimp only [submitted] at hx
    constructor
    · intro i
      apply (assignmentBound (fun j => x i j)).mp
      first
      | exact hx.1 i
      | ortopia_from hx
    · intro j
      apply (assignmentBound (fun i => x i j)).mp
      first
      | exact hx.2.1 j
      | exact hx.2 j
      | ortopia_from hx
end
#print axioms finding
#reduce finding.status
"""
