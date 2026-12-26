import Repair
import Mathlib.Tactic.NormNum
set_option autoImplicit false
noncomputable section
namespace R17
open WholeReference
-- 原稿 safety 的紧急制动能力 E_{js} 按列车与区段取值。
-- 两个区段各取后车峰速 2、D = 0、退出时刻差 1，比较两项和重叠顺序均为 1。
-- R15.safeByTime 第 23–24 行在该分支的有限放宽恰为 0。
-- 以下只证明两行不能由同一标量同时表达，不声称两组时刻构成完整列车运行图。
abbrev config : Parameter := ⟨2, 2, fun _ => 1⟩
def emergency (s : Seg config) : ℝ := if s.val = 0 then 1 else 2
def row (s : Seg config) := (2 : ℝ) / emergency s + 0 ≤ 1
def shared (d : Input config) :=
  (2 : ℝ) / d.emergencyBrake + d.safety - (3 - 1 - 1 - 1) * d.bigM ≤ 1
theorem result : (∀ s, 0 < emergency s) ∧ ¬ row 0 ∧ row 1 ∧
    (¬ ∃ E : ℝ, 0 < E ∧ ∀ s, (row s ↔ (2 : ℝ) / E ≤ 1)) ∧
    ∀ d : Input config, ¬ (∀ s, (row s ↔ shared d)) := by
  have no : ¬ row 0 := by norm_num [row, emergency, config]
  have yes : row 1 := by norm_num [row, emergency, config]
  refine ⟨?_, no, yes, ?_, ?_⟩
  · intro s
    unfold emergency
    split <;> norm_num
  · rintro ⟨E, _, h⟩
    exact no ((h 0).mpr ((h 1).mp yes))
  · intro d h
    exact no ((h 0).mpr ((h 1).mp yes))
end R17
end
#check R17.result
#print axioms R17.result
