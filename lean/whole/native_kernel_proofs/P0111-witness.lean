private def emptyWindow : Parameter := ⟨0,1⟩
private def emptyData : Input emptyWindow := ⟨1,1,fun _ _ => 0,fun _ => 1⟩
private theorem emptyRefutes (yes : (candidate emptyWindow).accepts emptyData) :
    ¬ (∀ p, ModelJudge.Equivalent (model p) (candidate p)) := by
  intro h
  apply NativeTransfer.differentDomainsAt (model emptyWindow) (candidate emptyWindow) emptyData _ (h emptyWindow)
  intro same
  have no : ¬ (model emptyWindow).accepts emptyData := by simp [model,emptyWindow]
  exact no (same.mpr yes)
