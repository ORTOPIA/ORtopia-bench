namespace InitialAction
variable {p : GParam}
/-- The ordinary holding integral ignores the singleton at time zero.
    Stieltjes adjustments retain the initial jump in both models. -/
def Flow (d : GInput p) : Prop :=
  ∀ f g, (∀ t, 0 < t → f t = g t) → d.halfLineIntegral f = d.halfLineIntegral g
theorem feas (d : GInput p) (x : GPlan p) :
    (gold p).feasible d x ↔ (submitted p).feasible d x := by
  constructor
  · rintro ⟨meas,mono,cost⟩
    refine ⟨meas,?_,fun w t => (mono w t).1,?_⟩
    · intro w
      exact ⟨fun s t h => ((mono w s).2 h.1).2.2 t h.2 |>.1,
             fun s t h => ((mono w s).2 h.1).2.2 t h.2 |>.2,
             fun s h => ((mono w s).2 h).1, fun s h => ((mono w s).2 h).2.1⟩
    · simpa only [neg_mul] using cost
  · rintro ⟨meas,mono,origin,cost⟩
    refine ⟨meas,?_,?_⟩
    · intro w t
      obtain ⟨u,v,a,b⟩ := mono w
      exact ⟨origin w t,fun h => ⟨a t h,b t h,fun s hs =>
        ⟨u t s ⟨h,hs⟩,v t s ⟨h,hs⟩⟩⟩⟩
    · simpa only [neg_mul] using cost

theorem value (d : GInput p) (L : Flow d) (x : GPlan p)
    (hx : (gold p).feasible d x) :
    (gold p).value d x = (submitted p).value d x := by
  simp only [gold,WholeReference.model,submitted,neg_mul]
  apply congrArg d.expectation
  funext w
  apply congrArg (fun y => y + _)
  apply congrArg (fun y => y + _)
  apply L
  intro t ht
  by_cases h : t - d.lead ≥ 0
  · simp only [if_neg ht.ne',if_pos h]
  · simp only [if_neg ht.ne',if_neg h,((hx.2.1 w _).1 (lt_of_not_ge h)).1]
end InitialAction

theorem effective (p : GParam) : PlanGraph.Equivalent
    {gold p with accepts := fun d => (gold p).accepts d ∧ InitialAction.Flow d}
    (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d h x hx => ⟨x,(InitialAction.feas d x).mp hx,rfl,(InitialAction.value d h.2 x hx).symm⟩
  · intro d h x hx
    have h' := (InitialAction.feas d x).mpr hx
    exact ⟨x,h',rfl,InitialAction.value d h.2 x h'⟩
end
#print axioms effective
