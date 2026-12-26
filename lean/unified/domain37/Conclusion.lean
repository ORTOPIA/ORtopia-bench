set_option autoImplicit false
noncomputable section
namespace Separation37

theorem noReformulation :
    ¬ ∀ p : WholeReference.Parameter,
      compatible (WholeReference.model p) (_root_.submitted p) := by
  intro all
  obtain ⟨p,h⟩ := verified
  exact negative h (all p)

theorem differentGraph :
    ¬ ∀ p : WholeReference.Parameter,
      PlanGraph.Equivalent (WholeReference.model p) (_root_.submitted p) :=
  fun g => noReformulation (fun p => fullGraph (g p))

end Separation37
end
#print axioms Separation37.verified
#print axioms Separation37.noReformulation
#print axioms Separation37.differentGraph
