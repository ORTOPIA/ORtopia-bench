import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
namespace Termination
-- Public-machine history is the same on the two branches of the first breakdown.
theorem indistinguishable (w : ℝ) : ¬ (w = 0 ∧ w = 1) := by
  rintro ⟨rfl, h⟩
  norm_num at h
theorem promises :
    (1/2:ℝ)*1-3 ≤ -(1/4) ∧ 1/2*3-1 ≥ (1/4:ℝ) ∧
    (2:ℝ)*3-1*((1/2)*1-3)=17/2 ∧
    (2:ℝ)*1-2*((1/2)*3-1)=1 := by norm_num
-- No utility measurable on the pre-specified common history can give both branch values.
theorem public_history {Hist : Type} (h : Hist) :
    ¬ ∃ f : Hist → ℝ, f h = 0 ∧ f h = 1 := by
  rintro ⟨f,hf⟩
  exact indistinguishable (f h) hf
#print axioms public_history
#print axioms indistinguishable
#print axioms promises
end Termination
