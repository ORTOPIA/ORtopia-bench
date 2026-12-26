import Repair
import Mathlib.Tactic.NormNum
set_option autoImplicit false
noncomputable section
namespace R17
open WholeReference
-- 原稿 lb、ub、signals 按相位分别给界。双环各相位取 5，周期均为 20，
-- 两个屏障段各为 10。这里只比较时长上下限的单行真值。
def lower (i : Phase) : ℝ := if i.val = 0 then 4 else 6
def upper (i : Phase) : ℝ := if i.val = 0 then 6 else 8
def admits (l u : ℝ) := l ≤ 5 ∧ 5 ≤ u
def row (i : Phase) := admits (lower i) (upper i)
theorem result : (∀ i, 0 ≤ lower i ∧ lower i ≤ upper i) ∧ row 0 ∧ ¬row 1 ∧
    (¬∃ l u : ℝ, ∀ i, (row i ↔ admits l u)) ∧
    ∀ {p : Parameter} (d : Input p),
      ¬ (∀ i, row i ↔ admits d.minGreen d.maxGreen) := by
  have yes : row 0 := by norm_num [row, admits, lower, upper, Phase]
  have no : ¬row 1 := by norm_num [row, admits, lower, upper, Phase]
  refine ⟨?_, yes, no, ?_, ?_⟩
  · intro i
    by_cases h : i.val = 0 <;> norm_num [lower, upper, h]
  · rintro ⟨l, u, h⟩
    exact no ((h 1).mpr ((h 0).mp yes))
  · intro p d h
    exact no ((h 1).mpr ((h 0).mp yes))
end R17
end
#check R17.result
#print axioms R17.result
