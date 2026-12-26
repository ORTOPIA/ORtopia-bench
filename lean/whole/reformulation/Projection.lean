namespace Projection
open ModelJudge
variable {I P V : Type} {a b : Model I P V}

/-- Keep only whether a feasible decision exists. Even a bijection of all
    decision coordinates has to preserve this fact on a shared input. -/
def PreservesExistence (a b : Model I P V) : Prop :=
  ∀ d, a.accepts d → (∃ x, a.feasible d x) → ∃ y, b.feasible d y

theorem empty (d : I) (x : a.Raw d) (hd : a.accepts d) (hx : a.feasible d x)
    (absent : ¬ ∃ y, b.feasible d y) : ¬ PreservesExistence a b :=
  fun h => absent (h d hd ⟨x,hx⟩)

/-- Project away all private variables and the entire objective.
    This also works for vector values and abstract cost spaces. -/
def Same (a b : Model I P V) : Prop :=
  ∀ d, a.accepts d → ∀ plan,
    (∃ x, a.feasible d x ∧ a.observe d x = plan) ↔
      ∃ y, b.feasible d y ∧ b.observe d y = plan

theorem refOnly (d : I) (x : a.Raw d) (hd : a.accepts d) (hx : a.feasible d x)
    (absent : ¬ ∃ y, b.feasible d y ∧ b.observe d y = a.observe d x) :
    ¬ Same a b := fun h => absent ((h d hd _).mp ⟨x,hx,rfl⟩)

theorem candOnly (d : I) (y : b.Raw d) (hd : a.accepts d) (hy : b.feasible d y)
    (absent : ¬ ∃ x, a.feasible d x ∧ a.observe d x = b.observe d y) :
    ¬ Same a b := fun h => absent ((h d hd _).mpr ⟨y,hy,rfl⟩)

theorem excludesPlan (d : I) (x : a.Raw d) (hd : a.accepts d) (hx : a.feasible d x)
    (absent : ∀ y : b.Raw d, b.observe d y = a.observe d x → b.feasible d y → False) :
    ¬ Same a b := by
  apply refOnly d x hd hx
  rintro ⟨y,hy,hplan⟩
  exact absent y hplan hy

end Projection
