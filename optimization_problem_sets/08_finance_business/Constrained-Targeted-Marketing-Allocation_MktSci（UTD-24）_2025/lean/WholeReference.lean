import ModelJudge
import ArchiveReference
import Mathlib.Data.Real.Basic

/- Individual personalization (1)–(2). Membership embeds each group's members
   injectively and Data.posCompared makes every denominator used in a comparison positive. -/
namespace WholeReference

structure Parameter where
  people : Nat
  actions : Nat
  groups : Nat

abbrev Input (p : Parameter) := P0045.Data ℝ p.people p.actions p.groups
abbrev Plan (p : Parameter) := P0045.Decision ℝ p.people p.actions
abbrev Value (_ : Parameter) := ℝ

noncomputable def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun _ => True
  feasible := P0045.Reference
  observe := fun _ x => x
  value := P0045.value
  sense := .max

end WholeReference
