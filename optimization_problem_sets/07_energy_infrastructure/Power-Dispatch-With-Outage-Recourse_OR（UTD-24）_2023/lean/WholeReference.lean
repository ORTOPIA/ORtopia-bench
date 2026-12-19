import ModelJudge
import Mathlib.Data.Real.Basic

/-! Three-generator, single-contingency extensive form.
All data in mathematical_model.tex:10–14 are fixed; there is one instance. -/
namespace WholeReference

abbrev Parameter := Unit
abbrev Input (_ : Parameter) := Unit
abbrev Value (_ : Parameter) := ℝ

/-- The six outputs and two continuous recourse decisions (TeX:13–14). -/
structure Dispatch where
  base₁ : ℝ
  base₂ : ℝ
  base₃ : ℝ
  outage₁ : ℝ
  outage₂ : ℝ
  outage₃ : ℝ
  shortage : ℝ
  adjustment : ℝ

abbrev Plan (_ : Parameter) := Dispatch

/-- Base bounds and balance (TeX:24–27), then the contingency (TeX:28–33).
The signed adjustment has no independent bound. -/
def feasible (x : Dispatch) : Prop :=
  (0 ≤ x.base₁ ∧ x.base₁ ≤ 1) ∧
  (0 ≤ x.base₂ ∧ x.base₂ ≤ 1) ∧
  (0 ≤ x.base₃ ∧ x.base₃ ≤ 1 / 4) ∧
  x.base₁ + x.base₂ + x.base₃ = 1 ∧
  x.outage₁ = 0 ∧ x.outage₂ = x.base₂ ∧
  x.outage₃ = x.base₃ + x.adjustment ∧
  (0 ≤ x.outage₃ ∧ x.outage₃ ≤ 1 / 4) ∧ 0 ≤ x.shortage ∧
  x.outage₁ + x.outage₂ + x.outage₃ + x.shortage = 1

/-- TeX:19–21. Fixed generation and shortage costs, in original units. -/
noncomputable def cost (x : Dispatch) : ℝ :=
  x.base₁ ^ 2 + x.base₂ ^ 2 + x.base₃ ^ 2 + 2 * x.base₃ +
  10 * x.shortage ^ 2 + 3 * x.shortage

noncomputable def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Dispatch
  sense := .min
  accepts := fun _ => True
  feasible := fun _ => feasible
  observe := fun _ x => x
  value := fun _ => cost

end WholeReference
