import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Real.Basic
namespace Switching
variable {E I J : Type} [AddCommGroup E] [Module ℝ E]
def product (G : I → E →ₗ[ℝ] E) : List I → E →ₗ[ℝ] E
  | [] => LinearMap.id
  | i :: w => (product G w).comp (G i)
def safe (A : J → E →ₗ[ℝ] ℝ) (b : J → ℝ) : Set E :=
  ⋂ j, (A j) ⁻¹' Set.Iic (b j)
def invariant (G : I → E →ₗ[ℝ] E) (P : Set E) : Set E :=
  ⋂ w : List I, (product G w) ⁻¹' P
inductive Reach (G : I → E →ₗ[ℝ] E) (x : E) : E → Prop where
  | initial : Reach G x x
  | step {y z} : Reach G x y → z ∈ convexHull ℝ (Set.range (fun i => G i y)) → Reach G x z
theorem stepSafe {G : I → E →ₗ[ℝ] E} {P : Set E} (hP : Convex ℝ P) {y : E}
    (hy : y ∈ invariant G P) {z} (hz : z ∈ convexHull ℝ (Set.range (fun i => G i y))) :
    z ∈ invariant G P := by
  apply convexHull_min _ (convex_iInter (fun w => hP.linear_preimage (product G w))) hz
  rintro _ ⟨i,rfl⟩
  apply Set.mem_iInter.mpr
  intro w
  exact Set.mem_iInter.mp hy (i::w)
theorem productsAreTrajectories (G : I → E →ₗ[ℝ] E) (w : List I) (x : E) :
    Reach G x (product G w x) := by
  have general : ∀ (w : List I) (y : E), Reach G x y → Reach G x (product G w y) := by
    intro w
    induction w with
    | nil => intro y hy; exact hy
    | cons i w ih =>
      intro y hy
      apply ih
      apply Reach.step hy
      exact subset_convexHull ℝ _ ⟨i,rfl⟩
  exact general w x .initial

theorem whole {G : I → E →ₗ[ℝ] E} (A : J → E →ₗ[ℝ] ℝ) (b : J → ℝ)
    (c : E →ₗ[ℝ] ℝ) (x : E) (z : ℝ) :
    ((∀ g ∈ Set.range (product G), g x ∈ safe A b) ∧ z = c x) ↔
    ((∀ w, product G w x ∈ safe A b) ∧
      (∀ y, Reach G x y → y ∈ safe A b) ∧ z = c x) := by
  constructor
  · rintro ⟨h,hz⟩
    have hw : ∀ w, product G w x ∈ safe A b := fun w => h _ ⟨w,rfl⟩
    refine ⟨hw,?_,hz⟩
    intro y hy
    have hp : Convex ℝ (safe A b) := convex_iInter (fun j => (convex_Iic (b j)).linear_preimage (A j))
    have hi : y ∈ invariant G (safe A b) := by
      induction hy with
      | initial => exact Set.mem_iInter.mpr hw
      | step _ hstep ih => exact stepSafe hp ih hstep
    exact Set.mem_iInter.mp hi []
  · rintro ⟨hw,_,hz⟩
    exact ⟨fun _ ⟨w,he⟩ => he ▸ hw w,hz⟩

theorem words {G : I → E →ₗ[ℝ] E} (A : J → E →ₗ[ℝ] ℝ) (b : J → ℝ)
    (c : E →ₗ[ℝ] ℝ) (x : E) (z : ℝ) :
    ((∀ g ∈ Set.range (product G), g x ∈ safe A b) ∧ z = c x) ↔
    ((∀ w, ∀ j, A j (product G w x) ≤ b j) ∧ z = c x) := by
  simp [safe,Set.mem_iInter,Set.mem_range]

/-- The convex trajectory constraint alone suffices. This direction does not
    require retaining the original constraints on products in the new model. -/
theorem reachOnly {G : I → E →ₗ[ℝ] E} (A : J → E →ₗ[ℝ] ℝ) (b : J → ℝ)
    (c : E →ₗ[ℝ] ℝ) (x : E) (z : ℝ) :
    ((∀ g ∈ Set.range (product G), g x ∈ safe A b) ∧ z = c x) ↔
    ((∀ y, Reach G x y → y ∈ safe A b) ∧ z = c x) := by
  constructor
  · intro h
    exact ((whole (G := G) A b c x z).mp h).2
  · rintro ⟨hr,hz⟩
    refine ⟨?_,hz⟩
    rintro _ ⟨w,rfl⟩
    exact hr _ (productsAreTrajectories G w x)
#print axioms reachOnly

#print axioms whole
#print axioms words
end Switching
