
private def grid : Parameter := ⟨2,0,1⟩
private def loadBus : Input grid where
  fromBus := fun l => Fin.elim0 l
  toBus := fun l => Fin.elim0 l
  busGenerators := fun b => if b.val = 0 then Finset.univ else ∅
  priced := Finset.univ
  productionCost := fun _ => 1
  sheddingCost := 1
  demand := fun _ => 0
  minAngle := 0
  maxAngle := 0
  available := fun _ => true
  susceptance := fun _ => 0
  minFlow := fun _ => 0
  maxFlow := fun _ => 0
  nodeMaxFlow := fun _ => 0
  nominal := fun _ => 0
  minPower := fun _ => 0
  maxPower := fun _ => 1
  rampUp := fun _ => 1
  rampDown := fun _ => 1
  parentPower := fun _ => 0

theorem wholeVerdict : ¬ (∀ p, ModelJudge.Equivalent (model p) (candidate p)) := by
  intro allModels
  apply NativeTransfer.differentDomainsAt (model grid) (candidate grid) loadBus _ (allModels grid)
  intro same
  have bad : nativeInputs grid loadBus := same.mp trivial
  norm_num [nativeInputs,grid,loadBus,Gen,Bus,Line,Fin.forall_fin_succ,Fin.sum_univ_succ] at bad
  have violation := bad (1 : Fin 2)
  norm_num at violation
