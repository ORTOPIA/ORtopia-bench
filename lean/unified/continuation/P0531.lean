import Submission
import PlanGraph
import Mathlib.Tactic.NormNum

namespace Information
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4100000
set_option maxRecDepth 13000

/- Two distinguishable worlds with identical zero-variance paths.
   The reference can use the full filtration. The submission also
   requires measurability for the smaller natural filtration.
   No objective or integration law is used to obtain the contradiction. -/
abbrev p : Parameter := ⟨Bool⟩
def step (w : Bool) (t : ℝ) := if 0 ≤ t ∧ w = true then (1:ℝ) else 0
def x : Plan p := ⟨step,fun _ _ => 0⟩
def d : Input p where
  lead := 1
  gamma := 1
  unitUp := 0
  unitDown := 0
  drift := 0
  variance := 0
  holding := fun _ => 0
  init := fun _ => 0
  brown := fun _ _ => 0
  cadlagNonnegativeTime := fun f => ∀ t, f t = 0
  convex := fun f => ∀ t, f t = 0
  piecewiseSmooth := fun f => ∀ t, f t = 0
  boundedSlope := fun f => ∀ t, f t = 0
  brownianLaw := fun μ v b => μ = 0 ∧ v = 0 ∧ ∀ w t, b w t = 0
  measurableAt := fun _ f => ∀ w, ∃ z, f w = z
  halfLineIntegral := fun _ => 0
  stieltjes := fun f g => f 0 * g 0
  expectation := fun f => (f true + f false)/2
  finiteIncrementMean := fun _ a b => ∀ w t, a w t ≤ 1 ∧ b w t ≤ 1

theorem legal : (model p).accepts d := by norm_num [model,d]
theorem good : (model p).feasible d x := by
  refine ⟨fun _ _ => ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩⟩,?_,?_⟩
  · intro w t
    constructor
    · intro h
      simp [x,step,not_le.mpr h]
    · intro h
      refine ⟨?_,le_rfl,?_⟩
      · simp [x,step]; split <;> simp
      · intro s hs
        simp [x,step,h,le_trans h hs]
  · intro w t
    simp [x,step]; split <;> simp
theorem bad : ¬ (submitted p).feasible d x := by
  intro h
  let F : (Bool → Prop) → Prop := fun A => A false ↔ A true
  have z := h.2.2.2.2.2.2 0 F
    ⟨le_rfl,⟨Iff.rfl, fun _ he => not_congr he,
      fun _ hs => exists_congr hs⟩,fun _ _ _ => Iff.rfl⟩ 0
  have k : step true 0 ≤ 0 := z.1.mp (by change step false 0 ≤ 0; simp [step])
  norm_num [step] at k
end
end Information

open Information
theorem verified : ¬ (∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  obtain ⟨y,hy,he,_⟩ := ((h p).2 d legal x ((WholeReference.model p).value d x)).mp
    ⟨x,good,rfl,rfl⟩
  change y = x at he
  subst y
  exact bad hy
#print axioms verified
