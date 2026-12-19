
private def boundary : Parameter := ⟨1,0,1,0,0,0⟩
private def testData : Input boundary where
  sourceNode := fun _ => true
  sinkNode := fun _ => true
  tail := fun _ _ => false
  head := fun _ _ => false
  pickup := fun _ _ => false
  dropoff := fun _ _ => false
  conflicts := fun _ _ => false
  required := fun _ _ => false
  cost := fun _ => 0
  energy := fun _ => 0
  capacity := 1

theorem wholeVerdict : ¬ (∀ p, ModelJudge.Equivalent (model p) (candidate p)) := by
  intro allModels
  apply NativeTransfer.differentDomainsAt (model boundary) (candidate boundary) testData _ (allModels boundary)
  have yes : (candidate boundary).accepts testData := by
    norm_num [candidate, nativeInputs, testData, boundary, Fin.forall_fin_succ, Fin.sum_univ_succ]
  intro same
  have no := same.mpr yes
  norm_num [model, terminalData, endpointData, distinctArcs, boundary, testData,
    Fin.forall_fin_succ, Fin.sum_univ_succ] at no
