theorem projectedInputs (p : Parameter) {k} (f : Frame p.node k) (d : Input p) :
    nativeInputs p d f.mask ↔ (model (compact p k)).accepts (thin f d) := by
  simp only [nativeInputs, model, groupGuard, orderedSlopes, validWeights, thin,ge_iff_le]
  tauto

theorem projectedFeasible (p : Parameter) {k} (f : Frame p.node k) (d : Input p) (x : Plan p) :
    nativeFeasible p d f.mask x ↔
      (model (compact p k)).feasible (thin f d) (restrictPlan f x) ∧ offZero f x := by
  unfold nativeFeasible
  rw [nodeGuard f]
  simp only [model,edgeGuard,maskedSum,linkGuard,offZero,edgeSpending,
    nodeSpending,flowBalance,edgeLink,firstPiece,secondPiece,valueDomain,flowDomain,edgeDomain,nodeDomain,
    thin,restrictPlan,ge_iff_le]
  tauto

theorem projectedValue (p : Parameter) {k} (f : Frame p.node k) (d : Input p) (x : Plan p) :
    nativeObjective p d f.mask x = (model (compact p k)).value (thin f d) (restrictPlan f x) := by
  rfl

def denseModel (p : Parameter) (mask : Fin p.node → Bool) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  sense := (candidate p).sense
  accepts := fun d => nativeInputs p d mask
  feasible := fun d x => nativeFeasible p d mask x
  observe := fun _ x => x
  value := fun d x => nativeObjective p d mask x

def compactModel (p : Parameter) {k} (f : Frame p.node k) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan (compact p k)
  sense := (model (compact p k)).sense
  accepts := fun d => (model (compact p k)).accepts (thin f d)
  feasible := fun d x => (model (compact p k)).feasible (thin f d) x
  observe := fun _ x => pad f x
  value := fun d x => (model (compact p k)).value (thin f d) x

theorem paddedEquivalence (p : Parameter) {k} (f : Frame p.node k) :
    ModelJudge.Equivalent (compactModel p f) (denseModel p f.mask) := by
  apply NativeTransfer.ofPlanPredicates (compactModel p f) (denseModel p f.mask) (fun _ => pad f) (fun _ => restrictPlan f) rfl
    (fun d => (projectedInputs p f d).symm)
  · intro d _ y hy
    have eqv := restrictPad f y
    have hf := (projectedFeasible p f d (pad f y)).mpr ⟨eqv.symm ▸ hy,padOff f y⟩
    exact ⟨hf,rfl,(projectedValue p f d (pad f y)).trans (congrArg ((model _).value (thin f d)) eqv)⟩
  · intro d _ x hx
    obtain ⟨hf,hz⟩ := (projectedFeasible p f d x).mp hx
    exact ⟨hf,padRestrict f x hz,(projectedValue p f d x).symm⟩

theorem wholeVerdict (p : Parameter) : ModelJudge.Equivalent (model p) (candidate p) := by
  let f := fullFrame p.node
  apply NativeTransfer.ofPlanPredicates (model p) (candidate p) (fun _ x => x) (fun _ x => x) rfl
  · intro d; exact (projectedInputs p f d).symm
  · intro d _ x hx
    exact ⟨(projectedFeasible p f d x).mpr ⟨hx, by intro i hi; cases hi⟩,rfl,rfl⟩
  · intro d _ x hx
    exact ⟨((projectedFeasible p f d x).mp hx).1,rfl,rfl⟩
