open WholeReference
open scoped BigOperators
theorem masked47 (p : GParam) (d : GInput p) (x : GPlan p) (h : (submitted p).feasible d x) :
    (∀ i j k, d.arc i j = false → x.takes i j k = false ∧ x.loadSlack i j k = 0 ∧ x.timeSlack i j k = 0) ∧
    (∀ i j k, d.arc i (.inr j) = false → x.actualLink i j k = 0 ∧ x.perceivedLink i j k = 0) ∧
    (gold p).value d x = (submitted p).value d x := by
  have hx := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨fun i j k e => hx.1 i j k (Bool.eq_false_iff.mp e),fun i j k e => hx.2 i j k (Bool.eq_false_iff.mp e),?_⟩
  dsimp only [gold,WholeReference.model,submitted]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change d.cost i j k * (if x.takes i j k then (1 : ℝ) else 0) = _
  cases e : d.arc i j
  · have ht := (hx.1 i j k (Bool.eq_false_iff.mp e)).1
    simp [ht]
  · simp

private theorem demand47 (p : GParam) (d : GInput p) (j : N p) :
    (∑ r, if j = Sum.inr (r,false) ∨ j = Sum.inr (r,true) then d.people r else 0) =
      (match j with | .inl _ => (0 : ℝ) | .inr a => d.people a.1) := by
  rcases j with z|⟨i,b⟩
  · simp
  · cases b <;> simp [eq_comm]
theorem effective (p : GParam) (d : GInput p) (x : GPlan p)
    (hd : (gold p).accepts d) (hx : (submitted p).feasible d x) :
    (gold p).feasible d x ∧ (gold p).observe d x = (submitted p).observe d x ∧
    (gold p).value d x = (submitted p).value d x := by
  obtain ⟨off,link,pay⟩ := masked47 p d x hx
  have gate (i j : N p) (k : K p) :
      (if d.arc i j = true ∧ x.takes i j k = true then (1 : ℝ) else 0) =
      (if x.takes i j k then (1 : ℝ) else 0) := by
    cases e : d.arc i j
    · simp [(off i j k e).1]
    · simp
  simp only [submitted,gate] at hx
  obtain ⟨rank,f9,f10,f11,f12,f13,f14,f15,f16,f17,f18,f19,f20,f21,f22,f23,f24,f25,f26,f27,
    f28,f29,f30,f31,f32,f33,f34,f35,f36,f37,_,_⟩ := hx
  have vehicle (r : I p) : Nonempty (K p) := by
    by_contra e
    haveI : IsEmpty (Fin p.vehicles) := ⟨fun k => e ⟨k⟩⟩
    have h := f9 (r,false)
    simp at h
  have legs := hd.2.2.2.1
  refine ⟨⟨⟨f9,?_,?_⟩,⟨?_,?_⟩,⟨?_,?_,?_,?_,?_⟩,off,link⟩,rfl,pay⟩
  · intro k
    exact ⟨(f13 k).1,(f13 k).2,(f11 k).1,(f12 k).1,(f11 k).2,(f12 k).2,fun c => (f10 k c).symm⟩
  · intro c k
    have low := f16 k c
    have high := f17 k c
    have flip (a : ℝ) : max a 0 = max 0 a := max_comm _ _
    simp only [flip] at low high
    exact ⟨low,high⟩
  · intro r k
    refine ⟨?_,f18 k r,(f25 k r).2.2,(f25 k r).2.1⟩
    apply (f19 k r).trans
    apply congrArg₂ (· - ·)
    · apply Finset.sum_congr rfl
      intro j _
      symm
      split
      · rfl
      · next hn =>
        have no : d.arc (.inr (r,false)) j = false := by
          apply Bool.eq_false_iff.mpr
          intro h
          rcases (legs _ _ h).2 with v|v
          · exact hn v.2
          · exact Bool.false_ne_true v.1
        simp [(off _ _ k no).1]
    · apply Finset.sum_congr rfl
      intro j _
      symm
      split
      · rfl
      · next hn =>
        have no : d.arc (.inr (r,true)) j = false := by
          apply Bool.eq_false_iff.mpr
          intro h
          rcases (legs _ _ h).2 with v|v
          · exact Bool.false_ne_true v.1
          · exact hn v.2
        simp [(off _ _ k no).1]
  · intro k
    exact ⟨(f20 k).1,(f20 k).2,(f21 k).1,(f21 k).2,(f23 k).1,le_trans (f23 k).1 (f23 k).2,(f23 k).2,
      f22 k,f24 k,f26 k⟩
  · intro i k
    have z := f30 k i
    have lo := max_le_iff.mp z.1
    have hi := le_min_iff.mp z.2
    have tm := max_le_iff.mp (f14 k i).1.1
    exact ⟨(f27 k i).1,(f27 k i).2,lo.2,lo.1,hi.1,hi.2,(f31 k i).2,(f31 k i).1,tm.2,tm.1,
      (f14 k i).1.2,(f14 k i).2⟩
  · intro k
    refine ⟨(f28 k).1,(f28 k).2,f33 k,?_⟩
    rw [← add_sub_assoc]
    exact f34 k
  · intro i j k h
    obtain ⟨load,bound⟩ := f29 k i j h
    obtain ⟨eq,v⟩ := f32 k i j h
    refine ⟨f15 k i j h,abs_le.mp bound,?_,?_,abs_le.mp v,?_⟩
    · intro first
      have hfirst : i = Sum.inl 0 ∨ ∃ r, i = Sum.inr (r,false) := by
        rcases i with z|⟨i,b⟩
        · left; exact congrArg Sum.inl ((beq_iff_eq z (0:Fin 4)).mp first)
        · right; cases b
          · exact ⟨i,rfl⟩
          · exact False.elim (Bool.false_ne_true first)
      rw [if_pos hfirst,demand47] at load
      cases j <;> exact load
    · intro second
      have hs : ¬ (i = Sum.inl 0 ∨ ∃ r, i = Sum.inr (r,false)) := by
        rintro (rfl|⟨r,rfl⟩) <;> exact Bool.false_ne_true second
      rw [if_neg hs,demand47,← sub_eq_add_neg] at load
      cases j <;> exact load
    · rw [mul_sub,mul_one] at eq
      linarith only [eq]
  · intro r
    obtain ⟨k⟩ := vehicle r
    exact ⟨(f25 k r).1,(f37 r).1.1,(f37 r).1.2,(f37 r).2⟩
  · intro j
    obtain ⟨k⟩ := vehicle j.1
    refine ⟨(f35 k (.inl 0) j).1,(f36 k (.inl 0) j).1,?_⟩
    intro i a e
    have u := (f35 a i j).2 e
    have v := (f36 a i j).2 e
    exact ⟨abs_le.mp u.2,abs_le.mp v.2,u.1,v.1⟩
end
#print axioms effective