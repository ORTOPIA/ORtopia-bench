  | ortopia_try 6000000 =>
    apply Finding.equivalent
    intro p
    apply samePlan
    · rfl
    · intro d x hd
      change _ ↔ actual_constraint p d x
      rw [cover_constraint p d x]
      have count (n : Nat) : (∑ _ : Fin n, (1 : ℝ)) = (n : ℝ) := by simp
      have hasNext {n : Nat} (j : Fin n) : ((j.val:ℝ)+1 < (n:ℝ)) ↔ j.val+1<n := by norm_cast
      have step {n : Nat} (j k : Fin n) : ((j.val:ℝ)=(k.val:ℝ)+1) ↔ j.val=k.val+1 := by norm_cast
      constructor
      · rintro ⟨w,a,b,c,e,h,j,r,xi,xw,xp,xu,yi,yw,yp,yu,z,s⟩
        refine ⟨w,?_,?_,fun i => ⟨xp i,xw i,xu i,xi i⟩,
          fun i k => ⟨yp i k,yw i k,yu i k,yi i k⟩,z,s,a,b,
          fun i k l t => (c i k l t).1,?_,?_,
          fun i k l => ⟨(h i k l).1,(h i k l).2,j i k l⟩,r⟩
        · intro i
          cases ha : x.picked i <;> simp [ha]
        · intro i k
          cases ha : x.level i k <;> simp [ha]
        · intro i k hk
          rw [count,hasNext] at hk
          let l : Fin (p.pieces i) := ⟨k.val+1,hk⟩
          exact (c i k l ((step l k).mpr rfl)).2
        · rintro i k l ⟨hl,hl'⟩
          rw [count] at hl'
          exact e i k l hl hl'
      · rintro ⟨w,_,_,u,v,z,s,a,b,c,e,h,j,r⟩
        refine ⟨w,a,b,?_,?_,fun i k l => ⟨(j i k l).1,(j i k l).2.1⟩,
          fun i k l => (j i k l).2.2,r,
          fun i => (u i).2.2.2,fun i => (u i).2.1,fun i => (u i).1,fun i => (u i).2.2.1,
          fun i k => (v i k).2.2.2,fun i k => (v i k).2.1,fun i k => (v i k).1,fun i k => (v i k).2.2.1,z,s⟩
        · intro i k l hl
          refine ⟨c i k l hl,e i k ?_⟩
          rw [count,hasNext,← (step l k).mp hl]
          exact l.isLt
        · intro i k l hl hl'
          exact h i k l ⟨hl,by rw [count]; exact hl'⟩
    · intro d x _ _
      rw [cover_objective p d x]
      rfl
