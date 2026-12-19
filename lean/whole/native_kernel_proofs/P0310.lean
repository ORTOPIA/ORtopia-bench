theorem partitionDetermined (p : Parameter) (d : Input p)
    (mem : Fin p.groups → Fin p.regions → Prop) (amount : Fin p.groups → ℝ) :
    nativeInputs p d mem amount ↔
      (∃ owner : Fin p.regions → Fin p.groups, ∀ g i, mem g i ↔ owner i=g) ∧
      (∀ g, amount g = ∑ i, if mem g i then ∑ l, d.demand i l else 0) ∧ legal d := by
  have unique : ((∀ i, ∃ g, ∃ j, mem g j ∧ i=j) ∧
    (∀ g h, g ≠ h → ∀ i, mem g i → ∀ j, mem h j → ¬ i=j)) ↔
    ∃ owner : Fin p.regions → Fin p.groups, ∀ g i, mem g i ↔ owner i=g := by
    constructor
    · rintro ⟨cover,disjoint⟩
      have member (i : Fin p.regions) : ∃ g, mem g i := by
        obtain ⟨g,j,h,rfl⟩ := cover i; exact ⟨g,h⟩
      let owner := fun i => Classical.choose (member i)
      have hm (i) : mem (owner i) i := Classical.choose_spec (member i)
      refine ⟨owner,fun g i => ⟨?_,?_⟩⟩
      · intro h; by_contra hn; exact disjoint _ _ hn i (hm i) i h rfl
      · rintro he; rw [← he]; exact hm i
    · rintro ⟨owner,h⟩
      constructor
      · intro i; exact ⟨owner i,i,(h _ _).mpr rfl,rfl⟩
      · intro g k ne i hi j hj eq
        subst j; exact ne (((h g i).mp hi).symm.trans ((h k i).mp hj))
  rw [← unique]
  simp only [nativeInputs,legal,ge_iff_le, forall_and]; tauto

theorem domainMatch (p : Parameter) (d : Input p) :
    nativeInputs p d (fun g i => d.regionGroup i=g) (groupDemand d) ↔ legal d := by
  rw [partitionDetermined]
  exact ⟨fun h => h.2.2, fun h => ⟨⟨d.regionGroup,fun _ _ => Iff.rfl⟩,fun _ => by simp only [groupDemand,groupIf],h⟩⟩

theorem shipmentMatch (p : Parameter) (d : Input p) (x : Plan p) (hd : legal d) :
    feasible d x ↔ (candidate p).feasible d x := by
  have volume (m : Fin p.centers) :
      (∑ l, ∑ g, ∑ i, if d.regionGroup i = g then d.volume l*x m i l else 0)
      = ∑ i, ∑ l, d.volume l*x m i l := by simp_rw [partitionSum d]; rw [Finset.sum_comm]
  have stock (m : Fin p.centers) (l : Fin p.kinds) := partitionSum d (fun i => x m i l)
  dsimp only [candidate,nativeFeasible]
  simp only [groupIf,stock,volume,ge_iff_le]
  constructor
  · intro h; have hz := zeroShip d x hd h
    unfold feasible at h; tauto
  · unfold feasible; tauto

theorem objectiveMatch (p : Parameter) (d : Input p) (x : Plan p) :
    (candidate p).value d x = (model p).value d x := by
  dsimp only [candidate,nativeObjective,model,groupScore,groupDemand]
  apply Finset.sum_congr rfl; intro g _
  have alloc := weightedThree d g (fun i m l => x m i l)
  have cost := weightedThree d g (fun i m l => (d.setup m l * d.elapsed i + d.transit m i l) * x m i l)
  simp only [groupIf]
  rw [alloc,cost]
  split <;> ring

theorem wholeVerdict (p : Parameter) : ModelJudge.Equivalent (model p) (candidate p) := by
  apply NativeTransfer.ofPlanPredicates (model p) (candidate p) (fun _ x => x) (fun _ x => x) rfl
  · intro d; exact (domainMatch p d).symm
  · intro d hd x hx; exact ⟨(shipmentMatch p d x hd).mp hx,rfl,objectiveMatch p d x⟩
  · intro d hd x hx; exact ⟨(shipmentMatch p d x ((domainMatch p d).mp hd)).mpr hx,rfl,(objectiveMatch p d x).symm⟩
