set_option autoImplicit false
-- The data change only their profile origin. Day n is entry n+1.
-- The left inverse recovers every input, including unused coordinates.
theorem ortopiaRecovery : ∀ p : GParam,
    (∀ d : GInput p, back (Ports.oneBased d) = d) ∧
    (WholeReference.model p).sense = (submitted p).sense ∧
    ∀ d, (WholeReference.model p).accepts d → ∀ plan v,
      PlanGraph.Reachable (WholeReference.model p) d plan v ↔
      PlanGraph.Reachable (submitted p) (Ports.oneBased d) plan v := R14
#print axioms ortopiaRecovery
