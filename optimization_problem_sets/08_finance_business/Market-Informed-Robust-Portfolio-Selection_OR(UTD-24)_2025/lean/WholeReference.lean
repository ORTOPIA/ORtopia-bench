import ModelJudge
import ArchiveReference
import Mathlib.Data.Real.Basic

/- Finite-sample second-order-cone formulation. Both prescribed admissible sets
   belong to the source data. All norms use the ordinary real square root. -/
namespace WholeReference

/- Choose the unique nonnegative real square root when it exists. The
   fallback agrees with the convention for a negative radicand. -/
private noncomputable def nonnegativeRoot (v : ℝ) : ℝ := by
  classical
  exact if h : ∃ r : ℝ, 0 ≤ r ∧ r * r = v then Classical.choose h else 0

structure Parameter where
  samples : Nat
  observationDim : Nat
  allocationDim : Nat

abbrev Input (p : Parameter) := Audit74.Data ℝ p.samples p.observationDim p.allocationDim
/- Observable portfolio and its chosen return level; conic certificates and
   sample epigraph variables may be represented differently by a candidate. -/
abbrev Plan (p : Parameter) := (Fin p.allocationDim → ℝ) × ℝ
abbrev Value (_ : Parameter) := ℝ

noncomputable def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Audit74.Choice ℝ p.samples p.allocationDim
  accepts := fun _ => 0 < p.samples ∧ 0 < p.observationDim ∧ 0 < p.allocationDim
  feasible := Audit74.reference nonnegativeRoot
  observe := fun _ x => (x.a, x.b)
  value := Audit74.referenceCost (fun n => (n : ℝ))
  sense := .min

end WholeReference
