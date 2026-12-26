import Search
import PlanGraph
namespace R20Probe
open RingExample
theorem checked :
    (WholeReference.model p).accepts d ∧
    (WholeReference.model p).sense = .min ∧ (submitted p).sense = .min ∧
    (WholeReference.model p).feasible d (offer 2) ∧ (submitted p).feasible d (offer 1) ∧
    (∀ x, (WholeReference.model p).feasible d x →
      (submitted p).value d (offer 1) < (WholeReference.model p).value d x) :=
  ⟨counterexample.1,rfl,rfl,counterexample.2.2.1,counterexample.2.2.2.1, fun x hx =>
    lt_of_lt_of_le (lt_add_one _) (counterexample.2.2.2.2 x hx)⟩
#print axioms checked
end R20Probe
