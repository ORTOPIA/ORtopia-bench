import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 800000
set_option linter.unusedVariables false

open scoped BigOperators

noncomputable section

-- With no orders and two future periods, one driver can work in both periods
-- because the artificial busy prediction has zero carryover.
private def case67Param : WholeReference.Parameter := ⟨0, 2, 1⟩

private def case67Input : WholeReference.Input case67Param where
  demand := fun _ => 1
  capacity := 1
  now := 0
  time := fun t => (t.val : ℝ) + 1
  transit := fun _ _ => 0
  service := 0
  deadline := 0
  busyNow := 0
  busyLater := fun _ => 0
  predictedCost := fun _ _ => some 0
  predictedBusy := fun m t k => if m = t then (k.val : ℝ) else 0

private def case67Plan : WholeReference.Plan case67Param where
  routes := ∅
  dispatch := fun _ => ⟨1, Nat.lt_succ_self 1⟩
  reserved := fun _ => 0

private theorem case67Accepted :
    (WholeReference.model case67Param).accepts case67Input := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact zero_lt_one
  · intro i
    exact Fin.elim0 i
  · intro t
    change (0 : ℝ) < (t.val : ℝ) + 1
    exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  · intro s t hst
    change (s.val : ℝ) + 1 < (t.val : ℝ) + 1
    exact add_lt_add_right (Nat.cast_lt.mpr (show s.val < t.val from hst)) 1
  · exact le_rfl
  · intro i j hij
    exact le_rfl
  · intro m t k hmt
    change (0 : ℝ) ≤ (if m = t then (k.val : ℝ) else 0)
    by_cases he : m = t
    · rw [if_pos he]
      exact Nat.cast_nonneg _
    · rw [if_neg he]
  · intro t k
    change (if t = t then (k.val : ℝ) else 0) = (k.val : ℝ)
    exact if_pos rfl
  · intro m t hmt
    change (if m = t then ((0 : ℕ) : ℝ) else 0) = 0
    simp only [Nat.cast_zero, ite_self]

private theorem case67Feasible :
    (WholeReference.model case67Param).feasible case67Input case67Plan := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    change r ∈ (∅ : Finset (List (Fin 0))) at hr
    simp at hr
  · exact Nat.zero_le 1
  · intro i
    exact Fin.elim0 i
  · intro t
    refine ⟨rfl, ?_, ?_⟩
    · exact Nat.zero_le 0
    · change Fin 2 at t
      change (∑ m : Fin 2,
        if m ≤ t then (if m = t then ((1 : ℕ) : ℝ) else 0) else 0) ≤
          ((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)
      rw [Finset.sum_eq_single t]
      · simp
      · intro m _ hne
        simp [hne]
      · intro hn
        exact (hn (Finset.mem_univ t)).elim

private theorem case67Diagonal (m : Fin 2) :
    case67Input.predictedBusy m m (case67Plan.dispatch m) = 1 := by
  change (if m = m then ((1 : ℕ) : ℝ) else 0) = 1
  rw [if_pos rfl, Nat.cast_one]

section
attribute [local instance] Classical.propDecidable

-- The submission sums both diagonal predictions in period two, requiring 2 ≤ 1.
private theorem case67Infeasible :
    ¬ (submitted case67Param).feasible case67Input case67Plan := by
  intro hf
  have hb := hf.2.2.2.2.2.2.2 (⟨1, Nat.lt_succ_self 1⟩ : Fin 2)
  change (∑ m : Fin 2,
    if m.val ≤ 1 then case67Input.predictedBusy m m (case67Plan.dispatch m)
    else (0 : ℝ)) ≤
      ((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) at hb
  have hs (m : Fin 2) :
      (if m.val ≤ 1 then case67Input.predictedBusy m m (case67Plan.dispatch m)
       else (0 : ℝ)) = 1 := by
    rw [if_pos (Nat.le_of_lt_succ m.isLt)]
    exact case67Diagonal m
  rw [Fin.sum_univ_two, hs, hs] at hb
  norm_num at hb

end
end

theorem verified : ¬ (∀ p : _root_.WholeReference.Parameter, _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p)) := by
  intro hall
  have hr : PlanGraph.Reachable (submitted case67Param) case67Input case67Plan
      ((WholeReference.model case67Param).value case67Input case67Plan) :=
    ((hall case67Param).2 case67Input case67Accepted _ _).mp
      ⟨case67Plan, case67Feasible, rfl, rfl⟩
  obtain ⟨y, hy, hobs, _⟩ := hr
  change y = case67Plan at hobs
  subst y
  exact case67Infeasible hy

#print axioms verified
