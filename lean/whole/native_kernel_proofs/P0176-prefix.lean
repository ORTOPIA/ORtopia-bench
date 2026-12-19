
structure NativePlan (p : Parameter) where
  business : Plan p
  square : Bus p → ℝ
  dot : Edge p → ℝ
  cross : Edge p → ℝ
  active : Edge p → ℝ
  reactive : Edge p → ℝ

def reconstruct {p} (d : Input p) (x : Plan p) : NativePlan p :=
  ⟨x,magnitudeSq x,dotV d x,crossV d x,flowP d x,flowQ d x⟩

theorem oneHotEndpoint {n : Nat} (q : Fin n → Prop) [DecidablePred q]
    (h : (∑ i, if q i then (1:ℝ) else 0) = 1) : ∃! i, q i := by
  classical
  have card : ((Finset.univ.filter q).card : ℝ)=1 := by
    simpa [← Finset.sum_filter] using h
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp (by exact_mod_cast card)
  have onlyAt (j : Fin n) : q j ↔ j=i := by
    have hj := congrArg (fun s : Finset (Fin n) => j ∈ s) hi
    simpa using Iff.of_eq hj
  exact ⟨i,(onlyAt i).mpr rfl,fun j hj => (onlyAt j).mp hj⟩

theorem endpointPair {A B : Type} (a : A) (b : B) (P : A → B → Prop) :
    (∀ i j, a=i ∧ b=j → P i j) ↔ P a b := by
  exact ⟨fun h => h a b ⟨rfl,rfl⟩,by intro h i j hij; rcases hij with ⟨rfl,rfl⟩; exact h⟩
theorem endpointStart {A : Type} (a : A) (P : A → Prop) :
    (∀ i, a=i → P i) ↔ P a := by
  exact ⟨fun h => h _ rfl,by rintro h i rfl; exact h⟩
theorem generatorRule (b : Bool) (a c : Prop) :
    (if b then a else c) ↔ ((b=true → a) ∧ (¬ b=true → c)) := by
  cases b <;> simp
