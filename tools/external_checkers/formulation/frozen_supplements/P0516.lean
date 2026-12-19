import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.Tactic.Linarith
open MeasureTheory
namespace Censor
abbrev History := List (ℝ × ℝ × ℝ)
abbrev Rule := ℝ → History → ℝ × ℝ
-- History is stored most-recent first, so list cons represents appending an observation.
noncomputable def reference (curve : ℝ → ℝ) (b h : ℝ) (pi : Rule) :
    List ℝ → ℝ → History → ℝ
  | [], _, _ => 0
  | e :: es, x, hist =>
    let p := (pi x hist).1
    let y := (pi x hist).2
    let d := curve p + e
    p * min d y - b * max (d-y) 0 - h * max (y-d) 0 +
      reference curve b h pi es (max (y-d) 0) ((p,y,min d y)::hist)
noncomputable def submitted (curve : ℝ → ℝ) (b h : ℝ) (pi : Rule) :
    List ℝ → ℝ → History → ℝ
  | [], _, _ => 0
  | e :: es, x, hist =>
    let p := (pi x hist).1
    let y := (pi x hist).2
    let d := curve p + e
    let o := min d y
    p * o - b * max (d-y) 0 - h * (y-o) +
      submitted curve b h pi es (y-o) ((p,y,o)::hist)
theorem stock (y d : ℝ) : y - min d y = max (y-d) 0 := by
  rcases le_total d y with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]
  · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h), sub_self]
theorem paths (curve : ℝ → ℝ) (b h : ℝ) (pi : Rule) (es : List ℝ) (x : ℝ) (hist : History) :
    submitted curve b h pi es x hist = reference curve b h pi es x hist := by
  induction es generalizing x hist with
  | nil => rfl
  | cons e es ih => simp only [submitted,reference,stock,ih]
theorem objective {Ω : Type} [MeasurableSpace Ω] (law : Measure Ω) (shock : Ω → List ℝ)
    (curve : ℝ → ℝ) (b h : ℝ) (pi : Rule) (x : ℝ) :
    (∫ w, submitted curve b h pi (shock w) x [] ∂law) =
    (∫ w, reference curve b h pi (shock w) x [] ∂law) := by
  simp only [paths]
def admissibleAction (lo hi x : ℝ) (a : ℝ × ℝ) : Prop :=
  lo ≤ a.1 ∧ a.1 ≤ hi ∧ x ≤ a.2
theorem action_sets (lo hi x : ℝ) (a : ℝ × ℝ) :
    admissibleAction lo hi x a ↔ a.1 ∈ Set.Icc lo hi ∧ a.2 ∈ Set.Ici x := by
  change (lo ≤ a.1 ∧ a.1 ≤ hi ∧ x ≤ a.2) ↔ (lo ≤ a.1 ∧ a.1 ≤ hi) ∧ x ≤ a.2
  exact and_assoc.symm
#print axioms action_sets
#print axioms paths
#print axioms objective
end Censor
