import Repair
import Mathlib.Tactic.NormNum
set_option autoImplicit false
noncomputable section
namespace R17
open WholeReference
-- 原稿 serviceM、serialService 允许按 (货架, 机器人, 后继机器人) 给定非负额度。
-- 两个货架都看不同机器人 0 到 1 的服务弧。弧未选，处理时长 2，两开始时刻取 0。
-- 题面保留未选弧上的有限放宽，未声明额度必然大到使该行失效。
-- 这里只测试给定数值下两行的真值，不主张存在完整排程使所有其余约束成立。
abbrev config : Parameter := ⟨2, 1, 2, 1, 1⟩
def limit (s : Shelf config) : ℝ := if s.val = 0 then 1 else 2
def row (m : ℝ) := 0 + 2 - m * (1 - 0) ≤ 0
theorem result :
    (0 : Robot config) ≠ 1 ∧ (∀ s, 0 ≤ limit s) ∧
    ¬ row (limit 0) ∧ row (limit 1) ∧
    (¬ ∃ m : ℝ, ∀ s, (row (limit s) ↔ row m)) ∧
    ∀ d : Input config, ¬ (∀ s, (row (limit s) ↔ row d.serviceM)) := by
  have no : ¬ row (limit 0) := by norm_num [row, limit, config]
  have yes : row (limit 1) := by norm_num [row, limit, config]
  refine ⟨by decide, ?_, no, yes, ?_, ?_⟩
  · intro s
    unfold limit
    split <;> norm_num
  · rintro ⟨m, h⟩
    exact no ((h 0).mpr ((h 1).mp yes))
  · intro d h
    exact no ((h 0).mpr ((h 1).mp yes))
end R17
end
#check R17.result
#print axioms R17.result
