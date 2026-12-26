-- Public P0500 contracts have strictly positive arrival rates and volumes.
-- The old batch identity also needs t>0. Derive it in each direction.
  | ortopia_try 450000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · intro d hd x hx
      refine ⟨x, ?_, rfl, rfl⟩
      refine ⟨hx.1, hx.2.1, ?_, hx.2.2.2⟩
      intro t z
      have c := hx.2.2.1 t z
      have ha : 0 < d.arrivals t z * d.volume z :=
        mul_pos (hd.2.2.2 t z).1 (hd.2.2.1 z).1
      have ht : 0 < x.interval t := lt_of_lt_of_le (one_div_pos.mpr ha) c.2.2.1
      have h := (BATCH_RULE _ _ ha.le ht).mpr ⟨ha,c.2.2.1⟩
      refine ⟨c.1,c.2.1,?_,c.2.2.2⟩
      first | exact h | exact (mul_comm _ _ ▸ h) | simpa only [mul_assoc] using h
    · intro d hd x hx
      refine ⟨x, ?_, rfl, rfl⟩
      refine ⟨hx.1, hx.2.1, ?_, hx.2.2.2⟩
      intro t z
      have c := hx.2.2.1 t z
      have ha : 0 < d.arrivals t z * d.volume z :=
        mul_pos (hd.2.2.2 t z).1 (hd.2.2.1 z).1
      have h : 1 ≤ (d.arrivals t z * d.volume z) * x.interval t := by
        first | exact c.2.2.1 | rw [mul_comm]; exact c.2.2.1 | simpa only [mul_assoc] using c.2.2.1
      have ht : 0 < x.interval t := by
        by_contra bad
        exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos ha.le (le_of_not_gt bad))) (lt_of_lt_of_le zero_lt_one h)
      exact ⟨c.1,c.2.1,((BATCH_RULE _ _ ha.le ht).mp h).2,c.2.2.2⟩
