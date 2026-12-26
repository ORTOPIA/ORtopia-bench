import Repair
import Mathlib.Tactic.NormNum
set_option autoImplicit false
noncomputable section
namespace R17
open WholeReference
-- 原稿 enable 容量行 ∑ q_p Z_p^{ki} ≤ Q_k，分别试把同一两人请求分到甲车或乙车。
-- 只比较该行在两种分配下的真值，未假定任一完整调度可行。
abbrev config : Parameter := ⟨1, 1, 2, 1⟩
def capacity (k : Bus config) : ℝ := if k.val = 0 then 1 else 2
def load (d : Input config) : ℝ := d.people 0
theorem result : (∀ k, 0 ≤ capacity k) ∧
    ¬ (2 ≤ capacity 0) ∧ (2 ≤ capacity 1) ∧
    (¬ ∃ q : ℝ, ∀ k, (2 ≤ capacity k ↔ 2 ≤ q)) ∧
    ∀ d : Input config, ¬ (∀ k, (2 ≤ capacity k ↔ load d ≤ d.seats)) := by
  have no : ¬ (2 ≤ capacity 0) := by norm_num [capacity, config]
  have yes : 2 ≤ capacity 1 := by norm_num [capacity, config]
  refine ⟨?_, no, yes, ?_, ?_⟩
  · intro k
    unfold capacity
    split <;> norm_num
  · rintro ⟨q, h⟩
    exact no ((h 0).mpr ((h 1).mp yes))
  · intro d h
    exact no ((h 0).mpr ((h 1).mp yes))
end R17
end
#check R17.result
#print axioms R17.result
