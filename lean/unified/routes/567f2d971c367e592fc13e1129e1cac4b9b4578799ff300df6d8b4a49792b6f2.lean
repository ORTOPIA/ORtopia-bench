import Joint
import Law

open WholeReference
attribute [local instance] H19.msT H19.brT

theorem completeIncrements : H19.JointLaw ∧ PPS.increments H19.base H19.N :=
  ⟨H19.jointLaw,H19.fromJoint H19.jointLaw⟩

theorem different19 :
    ¬ (∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) :=
  H19.graph_if completeIncrements.2

theorem target19 :
    ∃ (p : GParam) (D : Input p), (model p).accepts D ∧ ∃ v : Value p,
      (∃ x,(model p).feasible D x ∧ ∀ o, v o ≤ (model p).value D x o) ∧
      ¬∃ y,(submitted p).feasible D y ∧ ∀ o, v o ≤ (submitted p).value D y o :=
  H19.vector_if completeIncrements.2

#print axioms completeIncrements
#check completeIncrements
#print axioms target19
#check target19
#print axioms different19
#check different19
