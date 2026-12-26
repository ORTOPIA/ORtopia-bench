def existenceTest : Finding (∃ (q : Parameter) (a : Input q) (z : Plan q),
    (WholeReference.model q).accepts a ∧ (WholeReference.model q).feasible a z ∧
    ∀ y, (submitted q).feasible a y → False) := by
  classical
  first
  | ortopia_try 26000000 =>
    apply Finding.equivalent
    let q : Parameter := ⟨2,1,1,4⟩
    let a : Input q := ⟨fun _ => 3,fun i _ => i.val == 0,fun i => if i.val = 0 then 0 else (i.val:ℝ)-1,
      fun r i => i.val == r.val || i.val == 3,
      fun _ => 1,fun _ _ => 1,fun _ => 1,fun _ => 1,1,fun _ _ => 1,fun _ => 1,fun _ _ => true,
      0,fun _ => 0,0,fun _ => 0,fun _ => 0,0,fun _ => 0,fun _ _ => 0,fun _ => 0,fun _ => 0,
      fun _ _ => 0,fun _ => 0,0,fun i j => if i.val = 1 ∧ j.val = 2 then 2 else 0,fun _ => 1,10⟩
    let z : Plan q := ⟨fun r _ _ => if r.val = 0 then 1 else 0,fun _ => 0,fun _ => 1,
      fun r _ _ => if r.val = 0 then 1 else 0,
      fun r _ _ i => if r.val = 0 ∧ i.val = 2 then 1 else 0,
      fun r _ _ i j => if r.val = 0 ∧ ((i.val=0 ∧ j.val=2) ∨ (i.val=2 ∧ j.val=3)) then 1 else 0,
      fun _ => 0,fun r _ _ _ => if r.val = 0 then 1 else 0⟩
    refine ⟨q,a,z,?_,?_,?_⟩
    · change (WholeReference.model q).accepts a
      simp only [WholeReference.model, trainData, stationData, deadlineData, q, a,
        Fin.forall_fin_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
      norm_num [Fin.isValue]
    · change (WholeReference.model q).feasible a z
      simp only [WholeReference.model, demandLimit, selectedLoad, stationCapacity, trainCapacity,
        handlingCapacity, fixedAvailability, fixedDeadline, coachLink, coachLimit, coachLoad,
        dedicatedUse, dedicatedAvailability, originFlow, destinationFlow, incomingVisit,
        outgoingVisit, stationOrder, dedicatedDeadline, sectionLoad, quantityDomain, coachDomain,
        assignmentDomain, routeDomains, departureDomain, orderDomain, odEligibility,
        timeEligibility, inactiveCoordinates, q, a, z, Fin.forall_fin_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
      norm_num [Fin.isValue]
    · intro y hy
      change actual_constraint q a y at hy
      have dep : sub2 q a y := hy.2.2.1
      have start : sub16 q a y := hy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have due : sub20 q a y := hy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have h0 := (dep 0).2.2.1
      have h1 := start 1 0 0 1
      have h2 := due 1 0 0
      simp only [q,a,Fin.sum_univ_succ,Fin.sum_univ_zero] at h1 h2
      norm_num [Fin.isValue] at h1 h2
      linarith
  | exact .unknown
#print axioms existenceTest
#reduce match existenceTest.status with | .equivalent => "existence-separated" | _ => "existence-open"

