import Repair
import Mathlib.Tactic.NormNum
set_option autoImplicit false
noncomputable section
namespace R17
open WholeReference
-- 原稿 P、full、empty 按供应商和方向给出容积。只检查两条容积行。
-- 全期体积取 2，当天份额 1，空箱体积系数 1。两向各一车。
def row (volume : ℝ) := (2 : ℝ) * 1 ≤ volume * 1
theorem result : (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧ ¬row 1 ∧ row 2 ∧
    (¬∃ m : ℝ, (row 1 ↔ row m) ∧ (row 2 ↔ row m)) ∧
    ∀ {p : Parameter} (d : Input p),
      ¬ ((row 1 ↔ 2 * 1 ≤ d.truckVolume * 1) ∧
         (row 2 ↔ 1 * 2 * 1 ≤ d.truckVolume * 1)) := by
  have no : ¬row 1 := by norm_num [row]
  have yes : row 2 := by norm_num [row]
  refine ⟨by norm_num, by norm_num, no, yes, ?_, ?_⟩
  · rintro ⟨m, a, b⟩
    exact no (a.mpr (b.mp yes))
  · rintro p d ⟨a, b⟩
    exact no (a.mpr (by simpa only [one_mul] using b.mp yes))
end R17
end
#check R17.result
#print axioms R17.result
