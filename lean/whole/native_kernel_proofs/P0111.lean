theorem featureData (p : Parameter) (d : Input p) (a b : ℝ) (f : Features p)
    (hd : 0 < p.drivers) (ho : 0 < p.orders) :
    nativeInputs p d a b f ↔
      (∃ n : Nat, a = (n : ℝ)) ∧ 1 ≤ a ∧ (∃ n : Nat, b=(n:ℝ)) ∧ 1 ≤ b ∧
      (f.use=true → ∀ i j, d.attractiveness i j = f.base i + f.orderTypeCoef i * f.orderType j +
        f.fareCoef i * f.fare j - f.pickupCoef i * f.pickup i j + f.valueCoef i * f.destValue j) ∧
      (∀ i j, 0 ≤ d.attractiveness i j) ∧ (∀ i, 0 < d.decline i) := by
  have drivers : (0:ℝ) < p.drivers := by exact_mod_cast hd
  have orders : (0:ℝ) < p.orders := by exact_mod_cast ho
  simp only [nativeInputs,ge_iff_le] <;> tauto

theorem featureIndependence (p : Parameter) (d : Input p) (a b : ℝ) (f : Features p) (y : NativePlan p) :
    (nativeFeasible p d a b f y ↔ nativeFeasible p d a b (direct p) y) ∧
    nativeObjective p d a b f y = nativeObjective p d a b (direct p) y := ⟨Iff.rfl,rfl⟩

theorem calibratedInput (p : Parameter) (d : Input p) (hd : (model p).accepts d) :
    (candidate p).accepts d := by
  have a : 1 ≤ (d.maxExposure : ℝ) := by exact_mod_cast hd.2.2.2.1
  have b : 1 ≤ (d.maxMenu : ℝ) := by exact_mod_cast hd.2.2.1
  have drivers : (0:ℝ) < p.drivers := by exact_mod_cast hd.1
  have orders : (0:ℝ) < p.orders := by exact_mod_cast hd.2.1
  simp only [candidate,nativeInputs,direct,Bool.false_eq_true,false_implies,true_and,and_true,ge_iff_le]
  (repeat' apply And.intro) <;> first | exact ⟨_,rfl⟩ | assumption | exact hd.2.2.2.2.2 | exact hd.2.2.2.2.1

theorem restoreMenu (p : Parameter) (d : Input p) (y : NativePlan p) (hy : (candidate p).feasible d y) :
    expandMenu d (menu y) = y := by
  change nativeFeasible p d (d.maxExposure:ℝ) (d.maxMenu:ℝ) (direct p) y at hy
  unfold nativeFeasible at hy
  have binary : ∀ i j, y.display i j=0 ∨ y.display i j=1 := by pickNativeRow hy
  have display : (fun i j => bit (menu y i j)) = y.display := by
    funext i j; exact bitReal _ (binary i j)
  have prodU (i j) : d.attractiveness i j * y.display i j = displayedUtility d (menu y) i j := by
    rw [← utilBit]; exact congrArg (d.attractiveness i j * ·) (bitReal _ (binary i j)).symm
  have total : ∀ i, y.total i = d.decline i + ∑ j, d.attractiveness i j*y.display i j := by pickNativeRow hy
  have den : y.total = denom d (menu y) := funext fun i => by simpa [denom,prodU] using total i
  have prob : ∀ i j, y.prob i j = d.attractiveness i j * y.display i j / y.total i := by pickNativeRow hy
  have pr : y.prob = selectionProbability d (menu y) := by
    funext i j; simpa [selectionProbability,den,prodU,denom] using prob i j
  have refusal : ∀ i, y.refuse i = d.decline i / y.total i := by pickNativeRow hy
  have rf := funext refusal
  have matching : ∀ j, y.matchProb j = 1 - ∏ i, (1-y.prob i j) := by pickNativeRow hy
  cases y
  simp only [expandMenu, NativePlan.mk.injEq]
  exact ⟨display,den.symm,pr.symm,by simpa [← den] using rf.symm,by simpa [← pr] using (funext matching).symm⟩

theorem expandedFeasible (p : Parameter) (d : Input p) (hd : (model p).accepts d) (x : Plan p) :
    (model p).feasible d x ↔ (candidate p).feasible d (expandMenu d x) := by
  have prob (i j) : selectionProbability d x i j = displayedUtility d x i j / denom d x i := rfl
  simp only [model,candidate,nativeFeasible,expandMenu,oneBit,true_and,implies_true,forall_const,
    utilBit,← denomEq,← prob,distribution d hd x,denomPos d hd x,bitBound,ge_iff_le,eq_self,and_true] <;> tauto

private theorem acceptedReference (p : Parameter) (d : Input p)
    (hD : 0 < p.drivers) (hO : 0 < p.orders) (h : (candidate p).accepts d) : (model p).accepts d := by
  change nativeInputs p d (d.maxExposure : ℝ) (d.maxMenu : ℝ) (direct p) at h
  unfold nativeInputs at h
  have a : 1 ≤ (d.maxExposure : ℝ) := by tauto
  have b : 1 ≤ (d.maxMenu : ℝ) := by tauto
  exact ⟨hD,hO,by exact_mod_cast b,by exact_mod_cast a,by tauto,by tauto⟩

private theorem menuTransfer (p : Parameter)
    (domain : ∀ d, (candidate p).accepts d → (model p).accepts d) :
    ModelJudge.Equivalent (model p) (candidate p) := by
  have dom (d : Input p) : (model p).accepts d ↔ (candidate p).accepts d :=
    ⟨calibratedInput p d, domain d⟩
  apply NativeTransfer.ofPlanPredicates (model p) (candidate p) (fun d => expandMenu d) (fun _ => menu) rfl dom
  · intro d hd x hx; exact ⟨(expandedFeasible p d hd x).mp hx,menuBack d x,rfl⟩
  · intro d hd y hy
    have h := restoreMenu p d y hy
    exact ⟨(expandedFeasible p d ((dom d).mpr hd) (menu y)).mpr (h.symm ▸ hy),rfl,
      by change (candidate p).value d (expandMenu d (menu y)) = _; rw [h]⟩

theorem legalWindowTransfer (p : Parameter) (hD : 0 < p.drivers) (hO : 0 < p.orders) :
    ModelJudge.Equivalent (model p) (candidate p) :=
  menuTransfer p (fun d => acceptedReference p d hD hO)

def windowFinding : Pilot.Finding (∀ p, ModelJudge.Equivalent (model p) (candidate p)) := by
  first
  | apply Pilot.Finding.different; apply emptyRefutes
    solve | norm_num [candidate,nativeInputs,direct,emptyData,emptyWindow]
  | apply Pilot.Finding.equivalent
    intro p
    have allWindows (d : Input p) (a b : ℝ) (f : Features p) (h : nativeInputs p d a b f) :
        0 < p.drivers ∧ 0 < p.orders := by
      unfold nativeInputs at h
      have drivers : (0 : ℝ) < p.drivers := by tauto
      have orders : (0 : ℝ) < p.orders := by tauto
      exact ⟨by exact_mod_cast drivers,by exact_mod_cast orders⟩
    apply menuTransfer
    intro d h
    have limits := allWindows d _ _ _ h
    exact acceptedReference p d limits.1 limits.2 h
