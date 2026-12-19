import ModelJudge
import ArchiveReference
import Mathlib.Data.Real.Basic

/- Directed service and flow tables include the diagonal, as does the source
   cost; the service capacity rows apply only to distinct hubs. -/
namespace WholeReference

structure Parameter where
  nodes : Nat
  hubs : Nat
  services : Nat

abbrev Input (p : Parameter) := P0063.Data (Fin p.nodes) (Fin p.hubs) (Fin p.services) ℝ
structure Plan (p : Parameter) where
  assignment : Fin p.nodes → Fin p.hubs → Bool
  service : Fin p.hubs → Fin p.hubs → Fin p.services → Bool
  flow : Fin p.nodes → Fin p.hubs → Fin p.hubs → Fin p.services → ℝ
abbrev Value (_ : Parameter) := ℝ

noncomputable def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun _ => True
  feasible := fun d x => P0063.reference d x.assignment x.service x.flow
  observe := fun _ x => x
  value := fun d x => P0063.referenceCost d x.assignment x.service x.flow
  sense := .min

end WholeReference
