namespace InitialTime
variable {p : GParam}
structure Laws (d : GInput p) : Prop where
  mono : ∀ {e f}, d.almostSure e → (∀ w, e w → f w) → d.almostSure f
  both : ∀ {e f}, d.almostSure e → d.almostSure f → d.almostSure (fun w => e w ∧ f w)
  zero : ∀ f, d.integral 0 f = 0
  originA : ∀ i, d.almostSure (fun w => d.clockA w i 0 = 0)
  originS : ∀ i, d.almostSure (fun w => d.clockS w i 0 = 0)
  originH : ∀ i, d.almostSure (fun w => d.clockH w i 0 = 0)

/-- Recover the simultaneous zero event from individual clock origins.
    No restriction on event values along exceptional paths. -/
theorem simultaneous (d : GInput p) (L : Laws d)
    (e : p.World → Prop) (sure : d.almostSure e) :
    d.almostSure (fun w => ∀ i, d.clockA w i 0 = 0 ∧ d.clockS w i 0 = 0 ∧ d.clockH w i 0 = 0) := by
  let P := fun w i => d.clockA w i 0 = 0 ∧ d.clockS w i 0 = 0 ∧ d.clockH w i 0 = 0
  have aux : ∀ s : Finset (Fin p.nClassIdx), d.almostSure (fun w => ∀ i ∈ s, P w i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact L.mono sure (fun _ _ i hi => (Finset.not_mem_empty i hi).elim)
    | @insert i s _ ih =>
      have h := L.both (L.originA i) (L.both (L.originS i) (L.originH i))
      refine L.mono (L.both h ih) ?_
      rintro w ⟨hi,hs⟩ j hj
      rcases Finset.mem_insert.mp hj with h'|h'
      · subst j
        exact hi
      · exact hs j h'
  exact L.mono (aux Finset.univ) (fun w h i => h i (Finset.mem_univ i))

theorem clear (n m : Nat) (group : Fin n → Fin m) (x : Fin n → ℝ) (q : Fin m → ℝ)
    (pos : ∀ i, x i ≥ 0)
    (rows : ∀ j, q j = 0 - ∑ i, (if group i = j then x i else 0) ∧ q j ≥ 0) :
    (∀ j, q j = 0) ∧ ∀ i, x i = 0 := by
  have h (j : Fin m) (i : Fin n) : 0 ≤ (if group i = j then x i else 0) := by
    split <;> first | exact pos _ | exact le_refl _
  have s (j) := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => h j i)
  constructor
  · intro j
    obtain ⟨e,g⟩ := rows j
    linarith [s j]
  · intro i
    have hl := Finset.single_le_sum (s:=Finset.univ) (f:=fun k => if group k = group i then x k else 0)
      (fun k _ => h (group i) k) (Finset.mem_univ i)
    change (if group i = group i then x i else 0) ≤ ∑ k, (if group k = group i then x k else 0) at hl
    rw [if_pos rfl] at hl
    obtain ⟨e,g⟩ := rows (group i)
    linarith [pos i]

theorem feasibility (d : GInput p) (L : Laws d) (hd : (gold p).accepts d) (x : GPlan p) :
    (gold p).feasible d x ↔ (submitted p).feasible d x := by
  constructor
  · rintro ⟨staff,path,obs,h⟩
    refine ⟨staff,L.mono (L.both path h) ?_,obs,L.mono h ?_,L.mono h ?_,L.mono (L.both h (simultaneous d L _ h)) ?_⟩
    · rintro w ⟨a,b⟩ j
      exact ⟨(a j).1,(a j).2,fun t ht => (b t ht).1 j⟩
    · exact fun w hw t ht => (hw t ht).2.1
    · intro w hw t ht i
      obtain ⟨a,b,c⟩ := (hw t ht).2.2 i
      exact ⟨a,c,b⟩
    · rintro w ⟨hw,zero⟩
      have init := hw 0 ⟨le_rfl,hd.1.1⟩
      have cs := init.2.2
      have zz (i) := (zero i).1
      have zs (i) := (zero i).2.1
      have zh (i) := (zero i).2.2
      simp only [L.zero,zz,zs,zh,sub_zero] at cs ⊢
      have z := clear _ _ d.classOf (x.allocation w 0) (fun j => d.queueOf x.allocation w j 0)
        init.1 (fun i => (cs i).2)
      simp only [z.1,z.2,and_self]
      exact ⟨fun _ => trivial, fun _ => trivial⟩
  · rintro ⟨staff,path,obs,cap,h,_⟩
    refine ⟨staff,L.mono path (fun w hw i => ⟨(hw i).1,(hw i).2.1⟩),obs,
        L.mono (L.both path (L.both cap h)) ?_⟩
    rintro w ⟨hw,hc,hq⟩ t ht
    refine ⟨fun j => (hw j).2.2 t ht,hc t ht,?_⟩
    intro i
    obtain ⟨a,b,c⟩ := hq t ht i
    exact ⟨a,c,b⟩
end InitialTime

theorem effective (p : GParam) : PlanGraph.Equivalent
    {gold p with accepts := fun d => (gold p).accepts d ∧ InitialTime.Laws d} (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d h x hx => ⟨x,(InitialTime.feasibility d h.2 h.1 x).mp hx,rfl,rfl⟩
  · exact fun d h x hx => ⟨x,(InitialTime.feasibility d h.2 h.1 x).mpr hx,rfl,rfl⟩
end
#print axioms effective

