namespace Reflected
variable {p : GParam}
abbrev Idx (p : GParam) := Fin p.nBuffer
abbrev ctrl (d : GInput p) (x : GPlan p) (w : p.World) (t : ℝ) :=
  x.action (d.stateOf x.action w t)
/-- Laws of the Brownian, integration, reflection and filtration operators.
Interval exhaustion is used only on continuous nondecreasing push paths. -/
structure Laws (d : GInput p) : Prop where
  lift : ∀ a b, d.almostSure a → (∀ w, a w → b w) → d.almostSure b
  meet : ∀ a b, d.almostSure a → d.almostSure b → d.almostSure (fun w => a w ∧ b w)
  paths : d.brownian d.cov d.noise → d.almostSure (fun w =>
    ∀ i, d.continuousPath (fun t => d.noise w t i) ∧ d.noise w 0 i = 0)
  compose : ∀ a z, d.measurablePolicy a → d.nonanticipating z →
    d.nonanticipating (fun w t => a (z w t))
  causal : ∀ x, d.brownian d.cov d.noise → d.nonanticipating (ctrl d x) →
    d.nonanticipating (d.stateOf x.action) ∧ d.nonanticipating (d.pushOf x.action)
  linear : ∀ (z n f y u : ℝ → ℝ) (a b : ℝ),
    d.continuousPath n → d.continuousPath y → d.continuousPath u →
    (∃ l h, ∀ t, 0 ≤ t → l ≤ f t ∧ f t ≤ h) →
    (∀ t, 0 ≤ t → z t = a + n t - d.integral t f + y t - b * u t) →
    d.continuousPath z
  exhaustion : ∀ y (f : ℝ → Prop), d.continuousPath y →
    (∀ s t, 0 ≤ s → s ≤ t → y s ≤ y t) →
    (d.incrementMass y (fun s => s ≥ 0 ∧ f s) = 0 ↔
    ∀ t, 0 ≤ t → d.incrementMass y (fun s => s ≥ 0 ∧ s ≤ t ∧ f s) = 0)

theorem value (d : GInput p) (x : GPlan p) :
    (gold p).value d x = (submitted p).value d x := by
  simp only [gold,submitted,WholeReference.model,neg_mul,Finset.sum_add_distrib]

theorem feas (d : GInput p) (ha : (gold p).accepts d) (h : Laws d) (x : GPlan p) :
    (gold p).feasible d x ↔ (submitted p).feasible d x := by
  have br := ha.2.2.2.2.2.2.2
  have zr := ha.2.2.1.1
  have e (i : Idx p) : (if i = d.upstream then d.beta i else
      d.beta i - d.routing i * d.beta d.upstream) = d.beta i - d.routing i * d.beta d.upstream := by
    split
    · next hi => subst i; simp [zr]
    · rfl
  have j (i : Idx p) (r : ℝ) :
      (if i = d.upstream then 0 else d.routing i * r) = d.routing i * r := by
    split
    · next hi => subst i; simp [zr]
    · rfl
  simp only [gold,submitted,WholeReference.model,e,j,← add_sub_assoc]
  constructor
  · rintro ⟨m,b,⟨c,_⟩,y,z⟩
    have n := h.paths br
    refine ⟨⟨m,b⟩,⟨br,n⟩,⟨h.compose _ _ m c,?_⟩,?_,?_⟩
    · refine h.lift _ _ z ?_
      intro w hw i t ht
      exact b _ (fun k => (hw t ht k).1) i
    · refine h.lift _ _ (h.meet _ _ (h.meet _ _ n y) z) ?_
      rintro w ⟨⟨nw,yw⟩,zw⟩ i
      refine ⟨?_,(yw i).1,fun t ht => ⟨(zw t ht i).2,(zw t ht i).1⟩⟩
      apply h.linear _ (fun t => d.noise w t i) (fun t => ctrl d x w t i)
          (fun t => d.pushOf x.action w t i) (fun t => d.pushOf x.action w t d.upstream)
          (d.initial i) (d.routing i) (nw i).1 (yw i).2.2.1 (yw _).2.2.1
      · exact ⟨_,_,fun t ht => b _ (fun k => (zw t ht k).1) i⟩
      · exact fun t ht => (zw t ht i).2
    · refine h.lift _ _ y ?_
      intro w yw i
      obtain ⟨_,zero,cont,mono,mass⟩ := yw i
      refine ⟨cont,zero,?_⟩
      intro t ht
      refine ⟨?_,(h.exhaustion _ (fun s => d.stateOf x.action w s i > 0) cont
        (fun s u hs hu => mono s hs u hu)).mp mass t ht⟩
      intro s su
      exact ⟨zero ▸ mono 0 le_rfl s su.1,mono s su.1 t su.2⟩
  · rintro ⟨⟨m,b⟩,⟨bn,_⟩,⟨c,_⟩,z,y⟩
    refine ⟨m,b,h.causal x bn c,?_,?_⟩
    · refine h.lift _ _ (h.meet _ _ z y) ?_
      rintro w ⟨zw,yw⟩ i
      obtain ⟨cont,zero,r⟩ := yw i
      have mono (s t) (hs : 0 ≤ s) (ht : s ≤ t) :=
        ((r t (hs.trans ht)).1 s ⟨hs,ht⟩).2
      exact ⟨(zw i).2.1,zero,cont,fun s hs t ht => mono s t hs ht,
        (h.exhaustion _ (fun s => d.stateOf x.action w s i > 0) cont mono).mpr
          (fun t ht => (r t ht).2)⟩
    · refine h.lift _ _ z ?_
      intro w zw t ht i
      exact ⟨((zw i).2.2 t ht).2,((zw i).2.2 t ht).1⟩
end Reflected
theorem effective (p : GParam) : PlanGraph.Equivalent
    {gold p with accepts := fun d => (gold p).accepts d ∧ Reflected.Laws d} (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d h x hx => ⟨x,(Reflected.feas d h.1 h.2 x).mp hx,rfl,(Reflected.value d x).symm⟩
  · exact fun d h x hx => ⟨x,(Reflected.feas d h.1 h.2 x).mpr hx,rfl,Reflected.value d x⟩
end
#print axioms effective
