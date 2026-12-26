import Submission
set_option autoImplicit false
noncomputable section
open WholeReference
open scoped BigOperators
namespace Tests
theorem shift {p : Parameter} (d : Input p) (h : ℝ) (v : Fin p.periods) :
    periodBegin {d with periodStart := h} v = h + v.val*d.periodLength := rfl
theorem first {p : Parameter} (d : Input p) (hp : 0 < p.periods) :
    periodBegin {d with periodStart := -2} ⟨0,hp⟩ = -2 := by simp [periodBegin]
end Tests
end
