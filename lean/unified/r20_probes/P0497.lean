import Submission
import PlanGraph
import Mathlib.Tactic.Ring

namespace R20Probe
open WholeReference Classical
open scoped BigOperators
noncomputable section

variable {p : Parameter} (d : Input p) (x : Plan p) (i : Node p)

-- A scheduled service overwrites both branches of the failure recursion.
theorem reset (k m n g : Nat) (a : ℝ)
    (hs : ((x.chosen i).filter (fun u => u.val = k)).Nonempty)
    (hn : n < k) (hk : k < n + m) :
    risk d x i n g a m =
    risk d x i k k (∑ u ∈ (x.chosen i).filter (fun u => u.val = k), level x i u)
      (n + m - k) := by
  induction m generalizing n g a with
  | zero => omega
  | succ m ih =>
    have hm : m ≠ 0 := by omega
    rw [risk]
    simp only [if_neg hm]
    by_cases he : k = n + 1
    · subst k
      rw [if_pos hs, show n + (m+1) - (n+1) = m by omega]
    · have h1 : n + 1 < k := by omega
      have h2 : k < n + 1 + m := by omega
      rw [show n + (m+1) = n + 1 + m by omega]
      split
      · exact ih _ _ _ h1 h2
      · rw [ih _ _ _ h1 h2, ih _ g a h1 h2]
        ring

theorem exactRisk (t : Clock p) : fromLast d x i t = overflow d x i t.val := by
  unfold fromLast overflow
  by_cases ht : t.val = 0
  · simp only [if_pos ht]
  simp only [if_neg ht]
  let k := previous x i t.val
  by_cases hk : k = 0
  · have h0 : ((x.chosen i).filter (fun u => u.val = 0)) =
        if 0 ∈ x.chosen i then {0} else ∅ := by
      ext u
      by_cases hu : u = 0
      · subst u
        by_cases h : 0 ∈ x.chosen i <;> simp [h]
      · have hne : u.val ≠ 0 := fun h => hu (Fin.ext h)
        split <;> simp [hne, hu]
    dsimp [k] at hk
    rw [hk, h0]
    by_cases h : 0 ∈ x.chosen i <;> simp [h]
  · let s := ((x.chosen i).filter fun u => u.val < t.val)
    have hne : s.Nonempty := by
      by_contra h
      have hs := Finset.not_nonempty_iff_eq_empty.mp h
      apply hk
      change s.sup Fin.val = 0
      simp [hs]
    obtain ⟨u, hu, he⟩ := Finset.exists_mem_eq_sup s hne Fin.val
    have heq : k = u.val := he
    obtain ⟨hu', hlt⟩ := Finset.mem_filter.mp hu
    have hchosen : ((x.chosen i).filter fun v => v.val = k).Nonempty :=
      ⟨u, Finset.mem_filter.mpr ⟨hu', heq.symm⟩⟩
    rw [if_pos hchosen]
    symm
    simpa only [zero_add] using reset d x i k t.val 0 0
      (if 0 ∈ x.chosen i then level x i 0 else if d.observed i ≤ 0 then d.size i else d.observed i)
      hchosen (by omega) (by omega)

theorem score : (submitted p).value d x = (model p).value d x := by
  simp only [submitted, model, penalty, exactRisk]
  ring

theorem checked (p : Parameter) :
    PlanGraph.Equivalent (model p) (submitted p) := by
  refine PlanGraph.equivalentOfTransfers rfl ?_ ?_
  · intro d _ x hx
    exact ⟨x, hx, rfl, score d x⟩
  · intro d _ x hx
    exact ⟨x, hx, rfl, (score d x).symm⟩
#print axioms checked
end
end R20Probe
