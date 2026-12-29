import FullRecords

open WholeReference Ambulance526
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 2048

theorem checkedFullContract526 :
    ∀ (X D : Type) (k : SourceKernel.Contract (Input param) X (Plan param) (Value param) D)
      (read : Input param → X → Record526.Full → Record526.Matrix),
    ¬ PlanGraph.Strict.AllFeasible (model param)
        (SourceKernel.executable (Record526.physical k read) indexedSheet) ∧
    ¬ PlanGraph.Strict.AllFeasible (model param)
        (SourceKernel.source (Record526.physical k read) namedSheet) :=
  fun _ _ k read => ⟨Record526.fullStrict k read,Record526.fullNamed k read⟩

#print axioms Record526.records
#print axioms Record526.originalBorel
#print axioms Record526.referenceBorel
#print axioms Record526.xallBorel
#print axioms Record526.policyIff
#print axioms Record526.recoverAction
#print axioms Record526.anySubdomain
#print axioms Record526.redundant
#print axioms checkedFullContract526
