-- P0480. The public contract computes the radius recursively. No free
-- enclosing box is admitted. Tightness is a pair of absolute-value bounds.
def rows (d : Input p) (x : Plan p) :=
  ∀ t, |x.command t| ≤ 3 ∧ ∀ i,
    |center x t i - target d i| + radius d x t ≤ tolerance d i ∧
    |x.state t i - center x t i| ≤ radius d x t

theorem tight (a b v r e : ℝ) :
    (a-e ≤ b-r ∧ b+r ≤ a+e ∧ b-r ≤ v ∧ v ≤ b+r) ↔
    |b-a| + r ≤ e ∧ |v-b| ≤ r := by
  have aux : |b-a| + r ≤ e ↔ |b-a| ≤ e-r := le_sub_iff_add_le.symm
  rw [aux, abs_le, abs_le]
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem looseBoundary :
    |(0:ℝ)-4| ≤ 5 ∧ ¬ |(0:ℝ)-5| ≤ 4 ∧ |(1:ℝ)-5| ≤ 4 := by norm_num

theorem rowGold (d : Input p) (x : Plan p) (_ : (model p).accepts d) :
    (model p).feasible d x ↔ rows d x := by
  apply forall_congr'
  intro t
  exact and_congr abs_le.symm (forall_congr' fun i => tight _ _ _ _ _)
def score (d : Input p) (x : Plan p) := (model p).value d x
theorem scoreGold (d : Input p) (x : Plan p) (_ : (model p).accepts d) :
    (model p).value d x = score d x := rfl

