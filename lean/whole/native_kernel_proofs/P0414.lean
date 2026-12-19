
-- Discharge the duplicate-field obligation on an *independent* second table.
theorem nativeAlias (p : Parameter) (d : Input p)
    (dualTable : Fin p.customer → Fin p.facility → Bool) :
    nativeInputs p d dualTable ↔
      dualTable = (fun j i => d.eligible i j) ∧ (model p).accepts d := by
  constructor
  · intro h
    have he : ∀ i j, d.eligible i j = dualTable j i := by
      unfold nativeInputs at h
      aesop
    refine ⟨?_, ?_⟩
    · funext j i
      exact (he i j).symm
    · simpa [model, positiveLoad, nativeInputs, he] using h
  · rintro ⟨rfl,h⟩
    simpa [model, positiveLoad, nativeInputs] using h

theorem wholeVerdict (p : Parameter) :
    ModelJudge.Equivalent (model p) (candidate p) := by
  have dom (d : Input p) : (model p).accepts d ↔ (candidate p).accepts d := by
    change _ ↔ nativeInputs p d _
    rw [nativeAlias]
    simp
  have feasible (d : Input p) (hd : (model p).accepts d) (x : Plan p) :
      (model p).feasible d x ↔ (candidate p).feasible d x := by
    have hp : 0 < d.vehicleCap := hd
    classical
    have nbool (b : Bool) : (¬ b = true) ↔ b = false := by cases b <;> decide
    have fleet (i : Fin p.facility) :
        (x.fleet i = ∑ r, if d.starts r i = true then x.selected r else 0) ↔
        ((∑ r, if d.starts r i = true then x.selected r else 0) = x.fleet i) := eq_comm
    simp only [model, candidate, nativeFeasible, serveOnce, facilityLimit, allocationLink,
      routeLink, countFleet, minimumFleet, domains, ge_iff_le, div_le_iff hp, not_exists,
      nbool, fleet]
    tauto
  apply NativeTransfer.ofPlanPredicates (model p) (candidate p) (fun _ x => x) (fun _ x => x) rfl dom
  · intro d hd x hx
    exact ⟨(feasible d hd x).mp hx, rfl, rfl⟩
  · intro d hd x hx
    exact ⟨(feasible d ((dom d).mpr hd) x).mpr hx, rfl, rfl⟩
