import ModelJudge
import Continuous

namespace WholeReference
noncomputable section
set_option autoImplicit false

structure Parameter where
  Site : Type
  Line : Type

abbrev Input (p : Parameter) := TransitContinuous.Input p.Site p.Line
structure Plan (p : Parameter) where
  choose : TransitContinuous.History p.Site p.Line → TransitContinuous.Observation p.Site p.Line → TransitContinuous.Act
abbrev Value (_ : Parameter) := ℝ

open TransitContinuous
/-- An actual history policy on the continuous network. The path may contain
arbitrarily many rides. No bound taken from the layered instances is imposed. -/
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => dataOK d
  feasible := fun d x => respectsLinks d x.choose ∧ integralsOK d x.choose
  observe := fun _ x => x
  value := fun d x => success d x.choose
  sense := .max

end
end WholeReference
