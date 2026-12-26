import Seal
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
noncomputable section
namespace R15
open Classical PlanGraph
open scoped BigOperators
open WholeReference Water MeasureTheory
open scoped ENNReal
def observed (d : Data) (x : Policy) : Set Policy :=
  {z | ∀ᵐ w ∂d.paths, ∀ n, stock d x w n = stock d z w n ∧ act x w n = act z w n}
def reference : ModelJudge.Model Data (Set Policy) ℝ≥0∞ where
  Raw := fun _ => Policy
  accepts := valid
  feasible := (gold ()).feasible
  observe := observed
  value := (gold ()).value
  sense := .min
def proposal : ModelJudge.Model Data (Set Policy) ℝ≥0∞ where
  Raw := fun _ => Policy
  accepts := valid
  feasible := original
  observe := observed
  value := originalCost
  sense := .min
theorem sameLaw : Equivalent reference proposal := by
  apply equivalentOfTransfers
  · rfl
  · intro d hd x hx
    obtain ⟨h,eq,e⟩ := toOriginal hd hx
    refine ⟨_,h,?_,e⟩
    change observed d (normalized d x) = observed d x
    ext z
    constructor
    · intro hy
      change ∀ᵐ w ∂d.paths, _ at hy
      change ∀ᵐ w ∂d.paths, _
      filter_upwards [eq,hy] with w he hw n
      exact ⟨(he n).1.symm.trans (hw n).1,(he n).2.symm.trans (hw n).2⟩
    · intro hy
      change ∀ᵐ w ∂d.paths, _ at hy
      change ∀ᵐ w ∂d.paths, _
      filter_upwards [eq,hy] with w he hw n
      exact ⟨(he n).1.trans (hw n).1,(he n).2.trans (hw n).2⟩
  · intro d hd y hy
    have u := toGold hd hy
    exact ⟨y,u.1,rfl,u.2⟩
theorem result : Equivalent reference proposal ∧ ∀ (d : Data), valid d →
    (∀ x, (gold ()).feasible d x →
      original d (normalized d x) ∧
      (∀ᵐ w ∂d.paths, ∀ n, stock d (normalized d x) w n = stock d x w n ∧
        act (normalized d x) w n = act x w n) ∧
      originalCost d (normalized d x) = (gold ()).value d x) ∧
    ∀ b : ℝ≥0∞, (∃ x, (gold ()).feasible d x ∧ (gold ()).value d x ≤ b) ↔
      ∃ y, original d y ∧ originalCost d y ≤ b := by
  refine ⟨sameLaw,?_⟩
  intro d hd
  refine ⟨fun _ hx => toOriginal hd hx,?_⟩
  intro b
  constructor
  · rintro ⟨x,hx,hb⟩
    obtain ⟨h,_,e⟩ := toOriginal hd hx
    exact ⟨_,h,e.trans_le hb⟩
  · rintro ⟨y,hy,hb⟩
    obtain ⟨h,e⟩ := toGold hd hy
    exact ⟨_,h,e.trans_le hb⟩
end R15
end
#check R15.result
#print axioms R15.result
