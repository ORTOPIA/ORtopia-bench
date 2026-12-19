theorem independentDomain (p : Parameter) :
    nativeLooseInputs p ↔ ∃ f : Fin p.hubs → Fin p.nodes, Function.Injective f := by
  constructor
  · intro h
    change (p.hubs : ℝ) ≤ (p.nodes : ℝ) at h
    have hn : p.hubs ≤ p.nodes := by exact_mod_cast h
    exact ⟨fun i => i.castLE hn, fun i j hij => Fin.ext (congrArg (fun j : Fin p.nodes => j.val) hij)⟩
  · rintro ⟨f,hf⟩
    change (p.hubs : ℝ) ≤ (p.nodes : ℝ)
    have h := Fintype.card_le_of_injective f hf
    simp only [Fintype.card_fin] at h
    exact_mod_cast h


theorem viableInput (p : Parameter) (d : Input p) : nativeInputs p d := by
  have inj : Function.Injective d.node := fun _ _ h => d.distinctNodes _ _ h
  have h := Fintype.card_le_of_injective d.node inj
  simp only [Fintype.card_fin] at h
  change (p.hubs : ℝ) ≤ (p.nodes : ℝ)
  exact_mod_cast h

theorem readAllBinary {p : Parameter} (d : Input p) (y : NativePlan p)
    (h : nativeFeasible p d y) : toRaw (toBusiness y) = y := by
  have h1 : ∀ i k, y.assign i k = 0 ∨ y.assign i k = 1 := by
    unfold nativeFeasible at h
    pickNativeRow h
  have h2 : ∀ k l t, y.service k l t = 0 ∨ y.service k l t = 1 := by
    unfold nativeFeasible at h
    pickNativeRow h
  cases y with
  | mk a s f =>
    simp only [toRaw,toBusiness,NativePlan.mk.injEq]
    exact ⟨funext fun i => funext fun k => bitReadback _ (h1 i k),
      funext fun k => funext fun l => funext fun t => bitReadback _ (h2 k l t),trivial⟩

theorem sameFeasible (p : Parameter) (d : Input p) (x : Plan p) :
   (model p).feasible d x ↔ nativeFeasible p d (toRaw x) := by
  change P0063.reference d x.assignment x.service x.flow ↔ _
  rw [← P0063.feasible_iff d x.assignment x.service x.flow realSumLaws]
  simp only [P0063.candidate, nativeFeasible, toRaw, finiteTotal, bitDomain, hubLabels,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, implies_true, true_and, and_true, ge_iff_le]
  constructor <;> intro h <;> (casesm* _ ∧ _) <;> (repeat' apply And.intro) <;> assumption

theorem sameObjective (p : Parameter) (d : Input p) (x : Plan p) :
   (model p).value d x = nativeObjective p d (toRaw x) := by
  change P0063.referenceCost d x.assignment x.service x.flow = _
  rw [← P0063.min_cost_preserved d x.assignment x.service x.flow realSumLaws]
  simp [P0063.candidateCost,P0063.baseCost,nativeObjective,toRaw,finiteTotal,hubLabels, Fin.val_inj, add_assoc]

theorem wholeVerdict (p : Parameter) : ModelJudge.Equivalent (model p) (candidate p) := by
  apply NativeTransfer.ofPlanPredicates (model p) (candidate p) (fun _ => toRaw) (fun _ => toBusiness) rfl
  · intro d; exact ⟨fun _ => viableInput p d, fun _ => trivial⟩
  · intro d _ x hx
    exact ⟨(sameFeasible p d x).mp hx,businessRoundtrip x,(sameObjective p d x).symm⟩
  · intro d _ y hy
    have h := readAllBinary d y hy
    have hf := (sameFeasible p d (toBusiness y)).mpr (h.symm ▸ hy : nativeFeasible p d (toRaw (toBusiness y)))
    exact ⟨hf,rfl,(sameObjective p d (toBusiness y)).trans (congrArg (nativeObjective p d) h)⟩
