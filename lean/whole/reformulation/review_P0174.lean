open WholeReference
theorem effective (p : GParam) (d : GInput p) (y : (gold p).Raw d)
    (h : (gold p).feasible d y) :
    let x := y.1
    let z : GPlan p := { x with
      robotArrival := fun r j => if j = first p.shelves then 0 else x.robotArrival r j
      pickerArrival := fun a j => if j = first p.shelves then 0 else x.pickerArrival a j }
    (∀ r, z.robotArrival r (first p.shelves) = 0) ∧
    (∀ a, z.pickerArrival a (first p.shelves) = 0) ∧
    (submitted p).value d z = (gold p).value d y := by
  intro x z
  have hl : last p.shelves ≠ first p.shelves := by
    intro e
    have e' := congrArg Fin.val e
    simp [first,last] at e'
  refine ⟨fun r => if_pos rfl,fun a => if_pos rfl,?_⟩
  have eq : (fun r => z.robotArrival r (last p.shelves)) = (fun r => x.robotArrival r (last p.shelves)) :=
    funext (fun _ => if_neg hl)
  change sSup (Set.range (fun r => z.robotArrival r (last p.shelves))) = y.2
  rw [eq]
  have hh := h.2.2.2.2.2
  apply IsGreatest.csSup_eq
  refine ⟨hh.2,?_⟩
  rintro _ ⟨r,rfl⟩
  exact hh.1 r
end
#print axioms effective

