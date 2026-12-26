import WholeReference
open WholeReference
noncomputable section
open scoped BigOperators
namespace Candidate
open ArrivalLearning
abbrev PosteriorRule (p : WholeReference.Parameter) :=
  Nat → (Fin p.components → ℝ × ℝ × ℝ) → ℝ
def quote {p : WholeReference.Parameter} (d : ArrivalLearning.Input p)
    (g : PosteriorRule p) (sold : Nat) (b : ℝ) : EReal :=
  if p.units ≤ sold then ⊤ else (g (p.units-sold) (posterior d sold b) : EReal)
def submitted (p : WholeReference.Parameter) :
    ModelJudge.Model (ArrivalLearning.Input p) (WholeReference.Plan p) EReal where
  Raw := fun _ => PosteriorRule p × Realization p
  accepts := valuationLaw
  feasible := fun d x => admissible d x.2 ∧
    Measurable (fun z : Nat × (Fin p.components → ℝ × ℝ × ℝ) => x.1 z.1 z.2) ∧
    (∀ i b, 0 ≤ b → (x.2.price i b : EReal) = quote d x.1 i.val b)
  observe := fun _ x i exposure => x.2.price i exposure.val
  value := fun d x => (expectedPart d x.2 1 : EReal) - (expectedPart d x.2 (-1) : EReal)
  sense := .max
end Candidate
noncomputable def submitted := Candidate.submitted
end
