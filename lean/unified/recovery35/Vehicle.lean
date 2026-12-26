set_option autoImplicit false
namespace Road35
open WholeReference
-- Put back the original vehicle names. A route is restored intact,
-- including the waiting times and return time.
theorem unpack {p : GParam} {d : GInput p} (x : GPlan p)
    (h : (gold p).feasible d (Road31.reorder x)) : (gold p).feasible d x := by
  constructor
  · intro k r e
    obtain ⟨i,_,hi⟩ := Road.findRoute (Road.encode x) (k:=k) (r:=r) e
    let j : Fin p.vehicles := Fin.castLE (Road.bound (Road.encode x)) i
    have lt : j.val < (Road.encode x).m := i.isLt
    apply h.1 j r
    unfold Road31.reorder Road31.insertAt
    rw [dif_pos lt]
    exact congrArg some hi
  · intro j
    have c := h.2 j
    rw [← Road31.number d] at c ⊢
    unfold Road31.count at c ⊢
    rw [Road31.total] at c
    exact c
end Road35

theorem ortopiaRecovery : ∀ p : GParam,
    (WholeReference.model p).sense = (submitted p).sense ∧
    ∀ d, (WholeReference.model p).accepts d → ∀ x v,
      (PlanGraph.Reachable (WholeReference.model p) d x v ↔
       PlanGraph.Reachable (submitted p) d (Road31.reorder x) v) ∧
      (PlanGraph.Reachable (submitted p) d x v →
       PlanGraph.Reachable (WholeReference.model p) d x v) := by
  intro p
  refine ⟨rfl,?_⟩
  intro d hd x v
  have ex := (Road31.exchange p).2 d hd
  constructor
  · constructor
    · rintro ⟨w,hw,he,hv⟩
      change w = x at he
      subst w
      exact ⟨Road31.reorder x,(ex.1 x hw).1,rfl,((ex.1 x hw).2.2).trans hv⟩
    · rintro ⟨w,hw,he,hv⟩
      change w = Road31.reorder x at he
      subst w
      have h := Road35.unpack x (ex.2 _ hw).1
      exact ⟨x,h,rfl,(ex.1 x h).2.2.symm.trans hv⟩
  · rintro ⟨w,hw,he,hv⟩
    exact ⟨w,(ex.2 w hw).1,(ex.2 w hw).2.1.trans he,(ex.2 w hw).2.2.trans hv⟩
#print axioms ortopiaRecovery
