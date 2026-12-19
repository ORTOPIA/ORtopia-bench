
theorem inputHorizon (p : Parameter) (d : Input p) (n v : ℝ) :
    nativeInputs p d n v ↔ (p : ℝ) = n := by rfl

theorem unusedTarget (p : Parameter) (d : Input p) (v : ℝ) (h : d.target = none) (x : NativePlan p) :
    (nativeFeasible p d p v x ↔ nativeFeasible p d p 0 x) ∧
      nativeObjective p d p v x = nativeObjective p d p 0 x := by
  simp [nativeFeasible,nativeObjective,h]

theorem readBack (p : Parameter) (d : Input p) (y : NativePlan p) (h : (candidate p).feasible d y) :
    toRaw (toBusiness y) = y := by
  change nativeFeasible p d (p : ℝ) (d.target.getD 0) y at h
  have hu : ∀ t, y.chargeMode t = 0 ∨ y.chargeMode t = 1 := by
    unfold nativeFeasible at h; pickNativeRow h
  have hv : ∀ t, y.generationMode t = 0 ∨ y.generationMode t = 1 := by
    unfold nativeFeasible at h; pickNativeRow h
  cases y with
  | mk c g u v i e =>
    simp [toRaw,toBusiness,bitReadback _ (hu _),bitReadback _ (hv _)] at *

theorem sameValue (p : Parameter) (d : Input p) (x : Plan p) :
    (model p).value d x = (candidate p).value d (toRaw x) := by
  rw [StorageScore.paperValue]
  simp [candidate,nativeObjective,toRaw,P0062.reg,StorageScore.data,StorageScore.plan,
    StorageScore.prefixFin, StorageScore.extNow,Finset.sum_sub_distrib]

theorem sameFeasible (p : Parameter) (d : Input p) (x : Plan p) :
    (model p).feasible d x ↔ (candidate p).feasible d (toRaw x) := by
  rw [StorageScore.paperFeasible]
  simp only [candidate,nativeFeasible,toRaw,predecessor,bitDomain,implies_true,true_and,
    P0062.Reference,P0062.Boxes,P0062.Modes,P0062.Dynamics,P0062.Initial,P0062.RunBounds,
    P0062.Nonneg,P0062.delta,StorageScore.data,StorageScore.plan,StorageScore.allPeriod,
    StorageScore.extNow,StorageScore.extStart,StorageScore.extNext,StorageScore.extPrevious,
    StorageScore.optRule,StorageScore.prefixFin,Finset.sum_sub_distrib,forall_and,
    ge_iff_le,add_sub_assoc]
  constructor <;> intro h <;> (casesm* _ ∧ _) <;> (repeat' apply And.intro) <;>
    first | assumption | (intro ht; symm; solve_by_elim)

theorem wholeVerdict (p : Parameter) : ModelJudge.Equivalent (model p) (candidate p) := by
  apply NativeTransfer.ofPlanPredicates (model p) (candidate p) (fun _ => toRaw)
    (fun _ => toBusiness) rfl (fun _ => ⟨fun _ => rfl, fun _ => trivial⟩)
  · intro d _ x hx
    exact ⟨(sameFeasible p d x).mp hx,roundTrip x,(sameValue p d x).symm⟩
  · intro d _ y hy
    have h := readBack p d y hy
    have hf := (sameFeasible p d (toBusiness y)).mpr (h.symm ▸ hy)
    exact ⟨hf,rfl,(sameValue p d (toBusiness y)).trans (congrArg ((candidate p).value d) h)⟩
