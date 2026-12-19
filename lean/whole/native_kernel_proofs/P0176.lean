theorem unitRow {n : Nat} (q : Fin n → Prop) :
    ((∑ i, if q i then (1:ℝ) else 0) = 1) ↔ ∃! i, q i := by
  constructor
  · exact oneHotEndpoint q
  · rintro ⟨i,hi,hu⟩
    have h (j : Fin n) : q j ↔ j=i := ⟨fun hj => hu j hj, by rintro rfl; exact hi⟩
    simp [h]

theorem independentDomain (p : Parameter) (first last : Edge p → Bus p → Prop)
    (gen : Bus p → Bool) (cost : Bus p → ℝ) :
    nativeLooseInputs p first last gen cost ↔
      (∀ a, ∃! i, first a i) ∧ (∀ a, ∃! i, last a i) ∧
      (∀ i, gen i = true → 0 ≤ cost i) := by
  simp only [nativeLooseInputs, unitRow, ge_iff_le] <;> tauto


theorem auxiliariesDetermined {p} (d : Input p) (y : NativePlan p)
    (h : nativeFeasible p d y) : reconstruct d y.business = y := by
  unfold nativeFeasible at h
  have sq : ∀ i, y.square i = y.business.realV i*y.business.realV i + y.business.imagV i*y.business.imagV i := by pickNativeRow h
  have dt : ∀ a i j, d.fromBus a=i ∧ d.toBus a=j →
      y.dot a = y.business.realV i*y.business.realV j + y.business.imagV i*y.business.imagV j := by pickNativeRow h
  have cr : ∀ a i j, d.fromBus a=i ∧ d.toBus a=j →
      y.cross a = y.business.realV j*y.business.imagV i - y.business.realV i*y.business.imagV j := by pickNativeRow h
  have ap : ∀ a i, d.fromBus a=i → y.active a = (0 - d.conductance a*(y.square i-y.dot a)) + d.susceptance a*y.cross a := by pickNativeRow h
  have aq : ∀ a i, d.fromBus a=i → y.reactive a = d.susceptance a*(y.square i-y.dot a) + d.conductance a*y.cross a := by pickNativeRow h
  have hs : y.square = magnitudeSq y.business := funext fun i => by simpa [magnitudeSq,pow_two] using sq i
  have hd : y.dot = dotV d y.business := funext fun a => dt a _ _ ⟨rfl,rfl⟩
  have hc : y.cross = crossV d y.business := funext fun a => cr a _ _ ⟨rfl,rfl⟩
  have hp : y.active = flowP d y.business := funext fun a => by simpa [flowP,hs,hd,hc] using ap a _ rfl
  have hq : y.reactive = flowQ d y.business := funext fun a => by simpa [flowQ,hs,hd,hc] using aq a _ rfl
  cases y
  simp only [reconstruct,NativePlan.mk.injEq]
  exact ⟨trivial,hs.symm,hd.symm,hc.symm,hp.symm,hq.symm⟩

theorem wholeVerdict (p : Parameter) : ModelJudge.Equivalent (model p) (candidate p) := by
  have dom (d : Input p) : (model p).accepts d ↔ (candidate p).accepts d := by
    simp [model,candidate,legal,nativeInputs]
  have val (d : Input p) (x : Plan p) : (model p).value d x = (candidate p).value d (reconstruct d x) := by
    simp [model,candidate,nativeObjective,reconstruct,pow_two]
  have feas (d : Input p) (x : Plan p) : (model p).feasible d x ↔ (candidate p).feasible d (reconstruct d x) := by
    simp only [model,candidate,nativeFeasible,feasible,reconstruct,endpointPair,endpointStart,
      generatorRule,forall_and,imp_and,ge_iff_le,sub_zero,zero_sub,neg_mul,pow_two,
      magnitudeSq,dotV,crossV,flowP,flowQ,eq_self,implies_true,true_and,and_true]
    tauto
  apply NativeTransfer.ofPlanPredicates (model p) (candidate p) (fun d => reconstruct d)
    (fun _ y => y.business) rfl dom
  · intro d _ x hx
    exact ⟨(feas d x).mp hx,rfl,(val d x).symm⟩
  · intro d _ y hy
    have eq := auxiliariesDetermined d y hy
    exact ⟨(feas d y.business).mpr (eq.symm ▸ hy),rfl,(val d y.business).trans (congrArg ((candidate p).value d) eq)⟩
