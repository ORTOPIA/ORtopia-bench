open WholeReference
private theorem lengths177 {p : GParam} (d : GInput p) (a b : Node p) (l : List (Fin p)) :
    (let v := l.foldr (fun j (t : Node p × ℝ) => (some j,d.distance (some j) t.1+t.2)) (b,0)
     d.distance a v.1 + v.2) = distanceAlong d b a l := by
  induction l generalizing a with
  | nil => simp [distanceAlong]
  | cons j rest ih => exact congrArg (fun t => d.distance a (some j) + t) (ih (some j))

theorem effective (p : GParam) (d : GInput p) (x : GPlan p) :
    (∀ o ∈ x.selected, (submitted p).feasible d x → allowed d o) ∧
    (gold p).value d x = (submitted p).value d x := by
  constructor
  · intro o ho h
    have a := h.1 o ho
    exact ⟨a.1.1, le_trans a.2.2 (min_le_left _ _)⟩
  · dsimp only [gold,model,submitted]
    apply Finset.sum_congr rfl
    intro o _
    have a := lengths177 d o.departure o.reunion o.truck
    have b := lengths177 d o.departure o.reunion o.robot
    dsimp only at a b
    rw [a,b]
    unfold operationCost
    cases e : o.reunion <;> cases h : o.robot <;> simp [e,h,mul_comm]
theorem forward177 (p : GParam) (d : GInput p) (x : GPlan p) (hx : (submitted p).feasible d x) :
    (gold p).feasible d x ∧
    (gold p).observe d x = (submitted p).observe d x ∧
    (gold p).value d x = (submitted p).value d x := by
  have prev := effective p d x
  refine ⟨?_,rfl,prev.2⟩
  obtain ⟨a,b,c,e,f⟩ := hx
  change feasible d x
  refine ⟨?_,?_,?_,?_,?_,?_,e.1⟩
  · intro o ho
    exact ⟨(a o ho).1.1,le_trans (a o ho).2.2 (min_le_left _ _)⟩
  · intro v
    have hit := b v
    simp only [Finset.sum_boole] at hit
    obtain ⟨o,ho⟩ := Finset.card_pos.mp hit
    obtain ⟨hm,g⟩ := Finset.mem_filter.mp ho
    refine ⟨o,hm,?_⟩
    rcases g with h|h|⟨i,hi,eq⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨i,hi,eq.symm⟩)
  · intro v
    simpa using (c v).2
  · intro v
    simpa using (c v).1.symm
  · intro s hn v hv hu
    have g := f (fun j => decide (j ∈ s)) (by simp [hn]) v (by simp [hv])
    simp [hu] at g
    obtain ⟨o,ho⟩ := Finset.card_pos.mp g
    exact ⟨o,Finset.mem_filter.mp ho⟩
  · have g := e.2
    simp only [Finset.sum_boole] at g
    obtain ⟨o,ho⟩ := Finset.card_pos.mp g
    exact ⟨o,Finset.mem_filter.mp ho⟩
end
#print axioms effective
#print axioms forward177
