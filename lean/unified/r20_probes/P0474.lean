import Search
import PlanGraph
namespace R20Probe
open WholeReference R23Contract
theorem checked (p : Parameter) :
    PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  cases p
  refine PlanGraph.equivalentOfTransfers rfl ?_ ?_
  · intro d hd x hx
    obtain ⟨z,⟨_,hfeas,hscore⟩,_⟩ := allContracts hd x
    exact ⟨(x,z),hfeas.mp hx,rfl,hscore.symm⟩
  · intro d hd x hx
    rcases x with ⟨x,z⟩
    obtain ⟨q,⟨hcdf,hfeas,hscore⟩,_⟩ := allContracts hd x
    have hz : z = q := R23Contract.strict.injective (Eq.trans hx.1 hcdf.symm)
    subst z
    exact ⟨x,hfeas.mpr hx,rfl,hscore⟩
#print axioms checked
end R20Probe
