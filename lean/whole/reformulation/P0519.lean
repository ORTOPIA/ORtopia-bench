namespace LocalSupport
variable {p : GParam}
/-- Each observed finite stock/arrival/demand cylinder is supported.
This does not require individual infinite paths to have positive mass.
It holds for discrete demand paths built from supported finite prefixes,
but is an extra condition and is not asserted for arbitrary input laws. -/
structure Laws (d : GInput p) : Prop where
  mono : ∀ e f, d.almostSure e → (∀ w, e w → f w) → d.almostSure f
  countable : ∀ e : Nat → p.Omega → Prop, (∀ n, d.almostSure (e n)) →
    d.almostSure (fun w => ∀ n, e n w)
  support : ∀ e, d.almostSure e → ∀ z : ℝ, 0 ≤ z → ∀ n : Nat, ∀ w : p.Omega,
    ∃ v, e v ∧ d.demand v n = d.demand w n ∧
      d.stock z v n = d.stock z w n ∧ d.stock z v (n+1) = d.stock z w (n+1) ∧
      d.arrival z v n = d.arrival z w n ∧ d.arrival z v (n+1) = d.arrival z w (n+1)

theorem prefixCost (d : GInput p) (hd : (gold p).accepts d) (f : Nat → ℝ) (n : Nat) :
    d.prefixSum n f = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simpa using (hd.2.2.2.2.2 f).1
  | succ n ih =>
    rw [(hd.2.2.2.2.2 f).2 n,ih,Fin.sum_univ_castSucc]
    <;> rfl

theorem cost (d : GInput p) (hd : (gold p).accepts d) (x : GPlan p) :
    (gold p).value d x = (submitted p).value d x := by
  simp only [gold,WholeReference.model,submitted,prefixCost d hd]
  <;> rfl

theorem pipeline (n t : Nat) : (n+1)+t = n+t.succ := by omega

theorem feasible (d : GInput p) (L : Laws d) (x : GPlan p) :
    (gold p).feasible d x ↔ (submitted p).feasible d x := by
  simp only [gold,WholeReference.model,submitted,pipeline]
  constructor
  · rintro ⟨h,E⟩
    refine ⟨h,?_,?_,?_⟩
    · intro w
      constructor
      · obtain ⟨v,hv,_,eq,_⟩ := L.support _ E x.target h 0 w
        exact eq.symm.trans hv.1
      · intro t
        obtain ⟨v,hv,_,_,_,eq,_⟩ := L.support _ E x.target h t.val w
        exact eq.symm.trans ((hv.2 t.val).1 t.isLt)
    · intro w n
      obtain ⟨v,hv,hD,hS,hS',hA,hA'⟩ := L.support _ E x.target h n w
      obtain ⟨_,a,b,c,_⟩ := hv.2 n
      rw [hD,hS,hS',hA'] at c
      exact ⟨c,a.trans_eq hS,b.trans_eq hA⟩
    · intro n
      exact L.mono _ _ E (fun w hw => (hw.2 n).2.2.2.2)
  · rintro ⟨h,start,step,rec⟩
    refine ⟨h,L.mono _ _ (L.countable _ rec) ?_⟩
    intro w hw
    refine ⟨(start w).1,?_⟩
    intro n
    exact ⟨fun hn => (start w).2 ⟨n,hn⟩,(step w n).2.1,(step w n).2.2,(step w n).1,hw n⟩
end LocalSupport

theorem effective (p : GParam) : PlanGraph.Equivalent
    {gold p with accepts := fun d => (gold p).accepts d ∧ LocalSupport.Laws d} (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d h x hx => ⟨x,(LocalSupport.feasible d h.2 x).mp hx,rfl,(LocalSupport.cost d h.1 x).symm⟩
  · exact fun d h x hx => ⟨x,(LocalSupport.feasible d h.2 x).mpr hx,rfl,LocalSupport.cost d h.1 x⟩
end
#print axioms effective
