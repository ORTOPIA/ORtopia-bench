namespace NonnegativeTime
variable {p : GParam}
def ext (f : ℝ → ℝ) (t : ℝ) : ℝ := if t ≥ 0 then f t else 0
def canonical (x : GPlan p) : GPlan p := ⟨fun w => ext (x.up w), fun w => ext (x.down w)⟩

/-- Lebesgue holding costs ignore the singleton at zero. Costs for jumps
and integrability include the initial increment, so use closed half-lines. -/
structure Laws (d : GInput p) : Prop where
  flow : ∀ f g, (∀ t, 0 < t → f t = g t) → d.halfLineIntegral f = d.halfLineIntegral g
  jump : ∀ h f g, (∀ t, 0 ≤ t → f t = g t) → d.stieltjes h f = d.stieltjes h g
  mean : ∀ h u v u' v', (∀ w t, 0 ≤ t → u w t = u' w t) → (∀ w t, 0 ≤ t → v w t = v' w t) →
    (d.finiteIncrementMean h u v ↔ d.finiteIncrementMean h u' v')

theorem fixed {d : GInput p} {x : GPlan p} (hx : (gold p).feasible d x) : canonical x = x := by
  have up : (fun w => ext (x.up w)) = x.up := by
    funext w t
    by_cases h : t ≥ 0
    · exact if_pos h
    · exact (if_neg h).trans (((hx.2.1 w t).1 (lt_of_not_ge h)).1.symm)
  have down : (fun w => ext (x.down w)) = x.down := by
    funext w t
    by_cases h : t ≥ 0
    · exact if_pos h
    · exact (if_neg h).trans (((hx.2.1 w t).1 (lt_of_not_ge h)).2.symm)
  unfold canonical
  rw [up,down]

theorem forward (d : GInput p) (x : GPlan p) (hx : (gold p).feasible d x) :
    (submitted p).feasible d x := by
  obtain ⟨meas,mono,cost⟩ := hx
  refine ⟨meas,?_,?_⟩
  · intro w
    exact ⟨fun s t h => ((mono w s).2 h.1).2.2 t h.2 |>.1,
           fun s t h => ((mono w s).2 h.1).2.2 t h.2 |>.2,
           fun s h => ((mono w s).2 h).1, fun s h => ((mono w s).2 h).2.1⟩
  · simpa only [neg_mul] using cost

theorem backward (d : GInput p) (L : Laws d) (x : GPlan p) (hx : (submitted p).feasible d x) :
    (gold p).feasible d (canonical x) := by
  obtain ⟨meas,mono,cost⟩ := hx
  refine ⟨?_,?_,?_⟩
  · intro t ht
    simpa only [canonical, ext, if_pos ht] using meas t ht
  · intro w t
    obtain ⟨u,v,a,b⟩ := mono w
    constructor
    · intro h
      simp only [canonical, ext, if_neg (not_le.mpr h),and_self]
    · intro h
      simp only [canonical,ext,if_pos h]
      refine ⟨a t h,b t h,?_⟩
      intro s hs
      simp only [if_pos (le_trans h hs)]
      exact ⟨u t s ⟨h,hs⟩,v t s ⟨h,hs⟩⟩
  · have same := L.mean (fun t => Real.exp (-(d.gamma*t))) (canonical x).up (canonical x).down
      x.up x.down (fun _ _ ht => if_pos ht) (fun _ _ ht => if_pos ht)
    simpa only [neg_mul] using same.mpr cost

theorem value (d : GInput p) (L : Laws d) (x : GPlan p) :
    (gold p).value d (canonical x) = (submitted p).value d x := by
  simp only [gold,WholeReference.model,submitted,neg_mul,canonical]
  apply congrArg d.expectation
  funext w
  rw [L.jump _ (ext (x.up w)) (x.up w) (fun _ ht => if_pos ht),
      L.jump _ (ext (x.down w)) (x.down w) (fun _ ht => if_pos ht)]
  apply congrArg (fun y => y + _)
  apply congrArg (fun y => y + _)
  apply L.flow
  intro t ht
  simp only [ext,if_neg ht.ne',if_pos ht.le]

def output (p : GParam) := {submitted p with observe := fun d x => canonical (p:=p) ((submitted p).observe d x)}
end NonnegativeTime

theorem effective (p : GParam) : PlanGraph.Equivalent
    {gold p with accepts := fun d => (gold p).accepts d ∧ NonnegativeTime.Laws d}
    (NonnegativeTime.output p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d h x hx
    have eq := NonnegativeTime.fixed (d:=d) (x:=x) hx
    have cost := NonnegativeTime.value d h.2 x
    rw [eq] at cost
    exact ⟨x, NonnegativeTime.forward d x hx,eq,cost.symm⟩
  · intro d h x hx
    exact ⟨NonnegativeTime.canonical (p:=p) x, NonnegativeTime.backward d h.2 x hx,
      rfl,NonnegativeTime.value d h.2 x⟩
end
#print axioms effective
