import WholeReference

noncomputable section
open WholeReference Filter Classical
open scoped BigOperators Topology
theorem missingCost (c : Nat → Option ℝ) (t : Nat) (h : c t = none) : total c = none := by
  have hn : ¬∀ n, (c n).isSome = true := fun h' => by simpa [h] using h' t
  simp [total,hn]
theorem unitCostDiverges : total (fun _ => some 1) = some ⊤ := by
  unfold total
  rw [if_pos (by intro n; rfl)]
  have h : Tendsto (fun b : Nat => ((∑ _n in Finset.range b, (some (1 : ℝ)).getD 0 : ℝ) : EReal))
      atTop (𝓝 ⊤) := by
    simp only [Option.getD,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
    apply EReal.tendsto_nhds_top_iff_real.mpr
    intro b
    filter_upwards [eventually_gt_atTop (⌈b⌉₊)] with n hn
    have hh : b < (n:ℝ) := lt_of_le_of_lt (Nat.le_ceil b) (Nat.cast_lt.mpr hn)
    simpa using hh
  change (if hh : ∃ u, Tendsto (fun b : Nat => ((∑ _n in Finset.range b, (some (1 : ℝ)).getD 0 : ℝ) : EReal)) atTop (𝓝 u) then some (Classical.choose hh) else none) = some ⊤
  split
  · rename_i ht
    exact congrArg some (tendsto_nhds_unique (Classical.choose_spec ht) h)
  · rename_i hn
    exact False.elim (hn ⟨⊤,h⟩)
#print axioms unitCostDiverges
end
